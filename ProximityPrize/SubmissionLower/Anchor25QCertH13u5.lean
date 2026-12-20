import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup8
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

private abbrev pB_g13_5_0 := baseRank_87_42
private abbrev pT_g13_5_0 := tailRank_87_42
private theorem hpT_g13_5_0 : buildWUTables 87 42 = (pB_g13_5_0, pT_g13_5_0) := rank_eq_87_42
private abbrev pB_g13_5_1 := baseRank_58_26
private abbrev pT_g13_5_1 := tailRank_58_26
private theorem hpT_g13_5_1 : buildWUTables 58 26 = (pB_g13_5_1, pT_g13_5_1) := rank_eq_58_26
private abbrev pB_g13_5_2 := baseRank_80_38
private abbrev pT_g13_5_2 := tailRank_80_38
private theorem hpT_g13_5_2 : buildWUTables 80 38 = (pB_g13_5_2, pT_g13_5_2) := rank_eq_80_38
private abbrev pB_g13_5_11 := baseRank_75_38
private abbrev pT_g13_5_11 := tailRank_75_38
private theorem hpT_g13_5_11 : buildWUTables 75 38 = (pB_g13_5_11, pT_g13_5_11) := rank_eq_75_38
private abbrev pB_g13_5_14 := baseRank_66_31
private abbrev pT_g13_5_14 := tailRank_66_31
private theorem hpT_g13_5_14 : buildWUTables 66 31 = (pB_g13_5_14, pT_g13_5_14) := rank_eq_66_31
private abbrev pB_g13_5_15 := baseRank_53_25
private abbrev pT_g13_5_15 := tailRank_53_25
private theorem hpT_g13_5_15 : buildWUTables 53 25 = (pB_g13_5_15, pT_g13_5_15) := rank_eq_53_25
private def pTbl_g13_5 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g13_5_0, pT_g13_5_0)
  | 1 => (pB_g13_5_1, pT_g13_5_1)
  | 2 => (pB_g13_5_2, pT_g13_5_2)
  | 11 => (pB_g13_5_11, pT_g13_5_11)
  | 14 => (pB_g13_5_14, pT_g13_5_14)
  | 15 => (pB_g13_5_15, pT_g13_5_15)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_5_8_2 : statsWU 292 80 38 = (424281, 70195307, 22062261, 13936010309) := groupStats_292_80_38
private def ivs_g13_5_8 : List AQInterval := [⟨2, 245, 3, 1015065, 2184931, 0, 0, 0⟩, ⟨2, 240, 2, 2184932, 4266326, 169509114872, 168525498242, 0⟩, ⟨2, 261, 2, 4266327, 6560000, 0, 0, 0⟩]
private def mask_g13_5_8 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (424281, 70195307, 22062261, 13936010309)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_8 : checkProfileCanon true 8 13 5 ivs_g13_5_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_8) (mask := mask_g13_5_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_8_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_9_0 : statsWU 296 87 42 = (501423, 84789937, 28331195, 17105618397) := groupStats_296_87_42
private def ivs_g13_5_9 : List AQInterval := [⟨0, 258, 3, 1146136, 3029040, 11435623277, 10536829326, 0⟩, ⟨0, 257, 2, 3029041, 5884740, 109840490303, 109309359399, 0⟩, ⟨0, 266, 2, 5884741, 6560000, 0, 0, 0⟩]
private def mask_g13_5_9 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (501423, 84789937, 28331195, 17105618397)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_9 : checkProfileCanon true 9 13 5 ivs_g13_5_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_9) (mask := mask_g13_5_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_9_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_10_0 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) := groupStats_295_87_42
private def ivs_g13_5_10 : List AQInterval := [⟨0, 262, 3, 1277207, 3111185, 4533722416, 3739037541, 0⟩, ⟨0, 258, 2, 3111186, 5917529, 108944757700, 108377366100, 0⟩, ⟨0, 267, 2, 5917530, 6560000, 0, 0, 0⟩]
private def mask_g13_5_10 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (499445, 84204449, 28216858, 16932313949)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_10 : checkProfileCanon true 10 13 5 ivs_g13_5_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_10) (mask := mask_g13_5_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_10_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_11_0 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) := groupStats_294_87_42
private def ivs_g13_5_11 : List AQInterval := [⟨0, 263, 3, 1408278, 3037115, 0, 0, 0⟩, ⟨0, 256, 2, 3037116, 5629006, 134062201047, 133315394399, 0⟩, ⟨0, 263, 2, 5629007, 6560000, 0, 0, 0⟩]
private def mask_g13_5_11 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (497467, 83620939, 28102521, 16760178499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_11 : checkProfileCanon true 11 13 5 ivs_g13_5_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_11) (mask := mask_g13_5_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_11_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_12_0 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) := groupStats_293_87_42
private def ivs_g13_5_12 : List AQInterval := [⟨0, 259, 3, 1539349, 2796083, 0, 0, 0⟩, ⟨0, 249, 2, 2796084, 4818065, 185468404298, 184499799381, 0⟩, ⟨0, 263, 2, 4818066, 6560000, 0, 0, 0⟩]
private def mask_g13_5_12 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (495489, 83039407, 27988184, 16589208091)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_12 : checkProfileCanon true 12 13 5 ivs_g13_5_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_12) (mask := mask_g13_5_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_12_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_13_0 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) := groupStats_292_87_42
private theorem hst_g13_5_13_11 : statsWU 271 75 38 = (347529, 53423383, 16952598, 9847769711) := groupStats_271_75_38
private def ivs_g13_5_13 : List AQInterval := [⟨0, 258, 3, 1670420, 2434071, 0, 0, 0⟩, ⟨11, 236, 2, 2434072, 4784546, 44122546967, 43526471467, 0⟩, ⟨11, 259, 2, 4784547, 6560000, 0, 0, 0⟩]
private def mask_g13_5_13 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (493511, 82459853, 27873847, 16419398769)
  | 11 => (347529, 53423383, 16952598, 9847769711)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_13 : checkProfileCanon true 13 13 5 ivs_g13_5_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_13) (mask := mask_g13_5_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_13_0.symm | inr hi => subst hi; exact hst_g13_5_13_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_14_0 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) := groupStats_291_87_42
private theorem hst_g13_5_14_11 : statsWU 270 75 38 = (346047, 53021761, 16878745, 9738930149) := groupStats_270_75_38
private def ivs_g13_5_14 : List AQInterval := [⟨0, 261, 3, 1801491, 2312263, 0, 0, 0⟩, ⟨11, 233, 2, 2312264, 4371558, 57945745572, 56889407074, 0⟩, ⟨11, 259, 2, 4371559, 6560000, 0, 0, 0⟩]
private def mask_g13_5_14 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (491533, 81882277, 27759510, 16250746577)
  | 11 => (346047, 53021761, 16878745, 9738930149)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_14 : checkProfileCanon true 14 13 5 ivs_g13_5_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_14) (mask := mask_g13_5_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_14_0.symm | inr hi => subst hi; exact hst_g13_5_14_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_15_14 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) := groupStats_259_66_31
private def ivs_g13_5_15 : List AQInterval := [⟨14, 232, 2, 1932562, 5364804, 15756328281, 15426703843, 0⟩, ⟨14, 207, 1, 5364805, 6560000, 0, 0, 0⟩]
private def mask_g13_5_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261504, 38068320, 11221904, 6689885280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_15 : checkProfileCanon true 15 13 5 ivs_g13_5_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_15) (mask := mask_g13_5_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_16_14 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) := groupStats_258_66_31
private def ivs_g13_5_16 : List AQInterval := [⟨14, 233, 2, 2063633, 5474831, 3927037048, 3621640398, 0⟩, ⟨14, 208, 1, 5474832, 6560000, 0, 0, 0⟩]
private def mask_g13_5_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260352, 37769952, 11171488, 6612607968)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_16 : checkProfileCanon true 16 13 5 ivs_g13_5_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_16) (mask := mask_g13_5_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_17_14 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) := groupStats_257_66_31
private def ivs_g13_5_17 : List AQInterval := [⟨14, 236, 2, 2194704, 5549548, 3090320252, 2786914443, 0⟩, ⟨14, 208, 1, 5549549, 6560000, 0, 0, 0⟩]
private def mask_g13_5_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259200, 37472736, 11121072, 6535926240)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_17 : checkProfileCanon true 17 13 5 ivs_g13_5_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_17) (mask := mask_g13_5_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_18_14 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) := groupStats_256_66_31
private def ivs_g13_5_18 : List AQInterval := [⟨14, 238, 2, 2325775, 5577158, 0, 0, 0⟩, ⟨14, 209, 1, 5577159, 6560000, 0, 0, 0⟩]
private def mask_g13_5_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_5_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258048, 37176672, 11070656, 6459837792)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_18 : checkProfileCanon true 18 13 5 ivs_g13_5_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_18) (mask := mask_g13_5_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_14.symm)
    (by intro i hi; unfold mask_g13_5_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_5_19_11 : statsWU 265 75 38 = (338637, 51035881, 16509480, 9206699489) := groupStats_265_75_38
private def ivs_g13_5_19 : List AQInterval := [⟨11, 240, 2, 2456846, 4507214, 58370582858, 57483273953, 0⟩, ⟨11, 211, 1, 4507215, 6560000, 131760845338, 131591097219, 0⟩]
private def mask_g13_5_19 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (338637, 51035881, 16509480, 9206699489)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_19 : checkProfileCanon true 19 13 5 ivs_g13_5_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_19) (mask := mask_g13_5_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_19_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_20_11 : statsWU 264 75 38 = (337155, 50643151, 16435627, 9102626039) := groupStats_264_75_38
private def ivs_g13_5_20 : List AQInterval := [⟨11, 242, 2, 2587917, 4775954, 43859289681, 43103988301, 0⟩, ⟨11, 212, 1, 4775955, 6560000, 101441795008, 101302957327, 0⟩]
private def mask_g13_5_20 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (337155, 50643151, 16435627, 9102626039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_20 : checkProfileCanon true 20 13 5 ivs_g13_5_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_20) (mask := mask_g13_5_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_20_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_21_11 : statsWU 263 75 38 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_38
private def ivs_g13_5_21 : List AQInterval := [⟨11, 245, 2, 2718988, 4986015, 36798979465, 36124727655, 0⟩, ⟨11, 213, 1, 4986016, 6560000, 84654455760, 84521059386, 0⟩]
private def mask_g13_5_21 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_21 : checkProfileCanon true 21 13 5 ivs_g13_5_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_21) (mask := mask_g13_5_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_21_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_22_11 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_38
private def ivs_g13_5_22 : List AQInterval := [⟨11, 247, 2, 2850059, 5162721, 27514627225, 26935638462, 0⟩, ⟨11, 214, 1, 5162722, 6560000, 72073989957, 71942927187, 0⟩]
private def mask_g13_5_22 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_22 : checkProfileCanon true 22 13 5 ivs_g13_5_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_22) (mask := mask_g13_5_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_22_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_23_11 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_38
private def ivs_g13_5_23 : List AQInterval := [⟨11, 249, 2, 2981130, 5316730, 19484409129, 18979765969, 0⟩, ⟨11, 215, 1, 5316731, 6560000, 62633043751, 62502150090, 0⟩]
private def mask_g13_5_23 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_23 : checkProfileCanon true 23 13 5 ivs_g13_5_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_23) (mask := mask_g13_5_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_23_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_24_11 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_38
private def ivs_g13_5_24 : List AQInterval := [⟨11, 251, 2, 3112201, 5454211, 12313781790, 11868987463, 0⟩, ⟨11, 216, 1, 5454212, 6560000, 55509074639, 55376925926, 0⟩]
private def mask_g13_5_24 (i : Nat) : Bool := (i == 11)
private def pSt_g13_5_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_24 : checkProfileCanon true 24 13 5 ivs_g13_5_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_24) (mask := mask_g13_5_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_24_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_25_2 : statsWU 275 80 38 = (395772, 62098751, 20548190, 11635904189) := groupStats_275_80_38
private def ivs_g13_5_25 : List AQInterval := [⟨2, 260, 2, 3243272, 5168951, 103723116493, 102423442293, 0⟩, ⟨2, 272, 2, 5168952, 6560000, 0, 0, 0⟩]
private def mask_g13_5_25 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395772, 62098751, 20548190, 11635904189)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_25 : checkProfileCanon true 25 13 5 ivs_g13_5_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_25) (mask := mask_g13_5_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_25_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_26_2 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) := groupStats_274_80_38
private def ivs_g13_5_26 : List AQInterval := [⟨2, 263, 2, 3374343, 5449144, 83664876477, 82560354623, 0⟩, ⟨2, 273, 2, 5449145, 6560000, 0, 0, 0⟩]
private def mask_g13_5_26 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (394095, 61637576, 20459127, 11509081064)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_26 : checkProfileCanon true 26 13 5 ivs_g13_5_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_26) (mask := mask_g13_5_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_26_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_27_2 : statsWU 273 80 38 = (392418, 61178078, 20370064, 11383178612) := groupStats_273_80_38
private def ivs_g13_5_27 : List AQInterval := [⟨2, 265, 2, 3505414, 5656722, 63634123728, 62982451101, 0⟩, ⟨2, 274, 2, 5656723, 6560000, 0, 0, 0⟩]
private def mask_g13_5_27 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (392418, 61178078, 20370064, 11383178612)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_27 : checkProfileCanon true 27 13 5 ivs_g13_5_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_27) (mask := mask_g13_5_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_27_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_28_2 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) := groupStats_272_80_38
private def ivs_g13_5_28 : List AQInterval := [⟨2, 267, 2, 3636485, 5832920, 46895817474, 46317389704, 0⟩, ⟨2, 275, 2, 5832921, 6560000, 0, 0, 0⟩]
private def mask_g13_5_28 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (390741, 60720257, 20281001, 11258193479)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_28 : checkProfileCanon true 28 13 5 ivs_g13_5_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_28) (mask := mask_g13_5_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_28_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_29_2 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) := groupStats_271_80_38
private def ivs_g13_5_29 : List AQInterval := [⟨2, 269, 2, 3767556, 5992504, 31855069620, 31337338641, 0⟩, ⟨2, 276, 2, 5992505, 6560000, 0, 0, 0⟩]
private def mask_g13_5_29 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389064, 60264113, 20191938, 11134122311)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_29 : checkProfileCanon true 29 13 5 ivs_g13_5_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_29) (mask := mask_g13_5_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_29_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_30_2 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) := groupStats_270_80_38
private def ivs_g13_5_30 : List AQInterval := [⟨2, 271, 2, 3898627, 6135477, 18470078876, 17935855946, 0⟩, ⟨2, 277, 2, 6135478, 6560000, 0, 0, 0⟩]
private def mask_g13_5_30 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387387, 59809646, 20102875, 11010961754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_30 : checkProfileCanon true 30 13 5 ivs_g13_5_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_30) (mask := mask_g13_5_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_30_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_31_2 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) := groupStats_269_80_38
private def ivs_g13_5_31 : List AQInterval := [⟨2, 273, 2, 4029698, 6255992, 7185087444, 6660694757, 0⟩, ⟨2, 279, 2, 6255993, 6560000, 0, 0, 0⟩]
private def mask_g13_5_31 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (385710, 59356856, 20013812, 10888708454)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_31 : checkProfileCanon true 31 13 5 ivs_g13_5_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_31) (mask := mask_g13_5_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_31_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_32_2 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) := groupStats_268_80_38
private def ivs_g13_5_32 : List AQInterval := [⟨2, 275, 2, 4160769, 6331835, 0, 0, 0⟩, ⟨2, 282, 2, 6331836, 6560000, 0, 0, 0⟩]
private def mask_g13_5_32 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384033, 58905743, 19924749, 10767359057)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_32 : checkProfileCanon true 32 13 5 ivs_g13_5_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_32) (mask := mask_g13_5_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_32_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_33_2 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) := groupStats_267_80_38
private def ivs_g13_5_33 : List AQInterval := [⟨2, 278, 2, 4291840, 6353704, 0, 0, 0⟩, ⟨2, 232, 1, 6353705, 6560000, 188720904069, 188440575301, 0⟩]
private def mask_g13_5_33 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (382356, 58456307, 19835686, 10646910209)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_33 : checkProfileCanon true 33 13 5 ivs_g13_5_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_33) (mask := mask_g13_5_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_33_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_34_2 : statsWU 266 80 38 = (380679, 58008548, 19746623, 10527358556) := groupStats_266_80_38
private def ivs_g13_5_34 : List AQInterval := [⟨2, 279, 2, 4422911, 6202124, 0, 0, 0⟩, ⟨2, 236, 1, 6202125, 6560000, 232956584810, 232368041237, 0⟩]
private def mask_g13_5_34 (i : Nat) : Bool := (i == 2)
private def pSt_g13_5_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (380679, 58008548, 19746623, 10527358556)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_34 : checkProfileCanon true 34 13 5 ivs_g13_5_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_34) (mask := mask_g13_5_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_2.symm)
    (by intro i hi; unfold mask_g13_5_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_34_2.symm)
    (by decide +kernel)

private theorem hst_g13_5_35_0 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) := groupStats_270_87_42
private def ivs_g13_5_35 : List AQInterval := [⟨0, 277, 2, 4553982, 6560000, 0, 0, 0⟩]
private def mask_g13_5_35 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (449995, 70210099, 25358433, 12969341499)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_35 : checkProfileCanon true 35 13 5 ivs_g13_5_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_35) (mask := mask_g13_5_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_35_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_36_0 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) := groupStats_269_87_42
private def ivs_g13_5_36 : List AQInterval := [⟨0, 278, 2, 4685053, 6560000, 0, 0, 0⟩]
private def mask_g13_5_36 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (448017, 69676039, 25244096, 12825145299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_36 : checkProfileCanon true 36 13 5 ivs_g13_5_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_36) (mask := mask_g13_5_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_36_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_37_0 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) := groupStats_268_87_42
private def ivs_g13_5_37 : List AQInterval := [⟨0, 279, 2, 4816124, 6560000, 0, 0, 0⟩]
private def mask_g13_5_37 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (446039, 69143957, 25129759, 12682015241)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_37 : checkProfileCanon true 37 13 5 ivs_g13_5_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_37) (mask := mask_g13_5_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_37_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_38_0 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) := groupStats_267_87_42
private def ivs_g13_5_38 : List AQInterval := [⟨0, 281, 2, 4947195, 6560000, 0, 0, 0⟩]
private def mask_g13_5_38 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (444061, 68613853, 25015422, 12539947369)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_38 : checkProfileCanon true 38 13 5 ivs_g13_5_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_38) (mask := mask_g13_5_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_38_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_39_0 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) := groupStats_266_87_42
private def ivs_g13_5_39 : List AQInterval := [⟨0, 283, 2, 5078266, 6560000, 0, 0, 0⟩]
private def mask_g13_5_39 (i : Nat) : Bool := (i == 0)
private def pSt_g13_5_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (442083, 68085727, 24901085, 12398937727)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_39 : checkProfileCanon true 39 13 5 ivs_g13_5_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_39) (mask := mask_g13_5_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_0.symm)
    (by intro i hi; unfold mask_g13_5_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_39_0.symm)
    (by decide +kernel)

private theorem hst_g13_5_40_0 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) := groupStats_265_87_42
private theorem hst_g13_5_40_11 : statsWU 244 75 38 = (307515, 43099771, 14958567, 7181850299) := groupStats_244_75_38
private def ivs_g13_5_40 : List AQInterval := [⟨0, 286, 2, 5209337, 6502426, 0, 0, 0⟩, ⟨11, 224, 1, 6502427, 6560000, 77849964575, 77492989350, 0⟩]
private def mask_g13_5_40 (i : Nat) : Bool := (i == 0) || ((i == 11))
private def pSt_g13_5_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (440105, 67559579, 24786748, 12258982359)
  | 11 => (307515, 43099771, 14958567, 7181850299)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_40 : checkProfileCanon true 40 13 5 ivs_g13_5_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_40) (mask := mask_g13_5_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_11.symm)
    (by intro i hi; unfold mask_g13_5_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_40_0.symm | inr hi => subst hi; exact hst_g13_5_40_11.symm)
    (by decide +kernel)

private theorem hst_g13_5_41_0 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) := groupStats_264_87_42
private theorem hst_g13_5_41_1 : statsWU 169 58 26 = (125631, 12370050, 4679748, 1435595238) := groupStats_169_58_26
private def ivs_g13_5_41 : List AQInterval := [⟨0, 286, 2, 5340408, 6025183, 0, 0, 0⟩, ⟨1, 177, 1, 6025184, 6560000, 0, 0, 0⟩]
private def mask_g13_5_41 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_5_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (438127, 67035409, 24672411, 12120077309)
  | 1 => (125631, 12370050, 4679748, 1435595238)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_41 : checkProfileCanon true 41 13 5 ivs_g13_5_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_41) (mask := mask_g13_5_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_41_0.symm | inr hi => subst hi; exact hst_g13_5_41_1.symm)
    (by decide +kernel)

private theorem hst_g13_5_42_0 : statsWU 263 87 42 = (436149, 66513217, 24558074, 11982218621) := groupStats_263_87_42
private theorem hst_g13_5_42_1 : statsWU 168 58 26 = (124740, 12219471, 4645602, 1410147387) := groupStats_168_58_26
private def ivs_g13_5_42 : List AQInterval := [⟨0, 288, 2, 5471479, 5878356, 0, 0, 0⟩, ⟨1, 179, 1, 5878357, 6560000, 4420707292, 4349862173, 0⟩]
private def mask_g13_5_42 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_5_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (436149, 66513217, 24558074, 11982218621)
  | 1 => (124740, 12219471, 4645602, 1410147387)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_42 : checkProfileCanon true 42 13 5 ivs_g13_5_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_42) (mask := mask_g13_5_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_42_0.symm | inr hi => subst hi; exact hst_g13_5_42_1.symm)
    (by decide +kernel)

private theorem hst_g13_5_43_0 : statsWU 262 87 42 = (434171, 65993003, 24443737, 11845402339) := groupStats_262_87_42
private theorem hst_g13_5_43_1 : statsWU 167 58 26 = (123849, 12069783, 4611456, 1384999803) := groupStats_167_58_26
private def ivs_g13_5_43 : List AQInterval := [⟨0, 290, 2, 5602550, 5837392, 0, 0, 0⟩, ⟨1, 184, 1, 5837393, 6560000, 26177919767, 25891294428, 0⟩]
private def mask_g13_5_43 (i : Nat) : Bool := (i == 0) || ((i == 1))
private def pSt_g13_5_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (434171, 65993003, 24443737, 11845402339)
  | 1 => (123849, 12069783, 4611456, 1384999803)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_43 : checkProfileCanon true 43 13 5 ivs_g13_5_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_43) (mask := mask_g13_5_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_0.symm | inr hi => subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_43_0.symm | inr hi => subst hi; exact hst_g13_5_43_1.symm)
    (by decide +kernel)

private theorem hst_g13_5_44_15 : statsWU 147 53 25 = (91611, 7899658, 3122249, 799640374) := groupStats_147_53_25
private def ivs_g13_5_44 : List AQInterval := [⟨15, 172, 1, 5733621, 6560000, 0, 0, 0⟩]
private def mask_g13_5_44 (i : Nat) : Bool := (i == 15)
private def pSt_g13_5_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 15 => (91611, 7899658, 3122249, 799640374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_44 : checkProfileCanon true 44 13 5 ivs_g13_5_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_44) (mask := mask_g13_5_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_15.symm)
    (by intro i hi; unfold mask_g13_5_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_44_15.symm)
    (by decide +kernel)

private theorem hst_g13_5_45_1 : statsWU 165 58 26 = (122067, 11773080, 4543164, 1335598308) := groupStats_165_58_26
private theorem hst_g13_5_45_15 : statsWU 146 53 25 = (90857, 7788820, 3095768, 783347188) := groupStats_146_53_25
private def ivs_g13_5_45 : List AQInterval := [⟨15, 174, 1, 5864692, 6359531, 0, 0, 0⟩, ⟨1, 179, 1, 6359532, 6560000, 0, 0, 0⟩]
private def mask_g13_5_45 (i : Nat) : Bool := (i == 1) || ((i == 15))
private def pSt_g13_5_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (122067, 11773080, 4543164, 1335598308)
  | 15 => (90857, 7788820, 3095768, 783347188)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_45 : checkProfileCanon true 45 13 5 ivs_g13_5_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_45) (mask := mask_g13_5_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_5_1.symm | inr hi => subst hi; exact hpT_g13_5_15.symm)
    (by intro i hi; unfold mask_g13_5_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_5_45_1.symm | inr hi => subst hi; exact hst_g13_5_45_15.symm)
    (by decide +kernel)

private theorem hst_g13_5_46_1 : statsWU 164 58 26 = (121176, 11626065, 4509018, 1311340833) := groupStats_164_58_26
private def ivs_g13_5_46 : List AQInterval := [⟨1, 186, 1, 5995763, 6560000, 22201386397, 21951753978, 0⟩]
private def mask_g13_5_46 (i : Nat) : Bool := (i == 1)
private def pSt_g13_5_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 1 => (121176, 11626065, 4509018, 1311340833)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_5_46 : checkProfileCanon true 46 13 5 ivs_g13_5_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_5) (ySt := yStLit) (pSt := pSt_g13_5_46) (mask := mask_g13_5_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_5_1.symm)
    (by intro i hi; unfold mask_g13_5_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_5_46_1.symm)
    (by decide +kernel)

theorem groupHi_13_5_ok (d : Nat) (hd1 : 8 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 5 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => exact ⟨ivs_g13_5_8, hpr_g13_5_8⟩
  | 9 => exact ⟨ivs_g13_5_9, hpr_g13_5_9⟩
  | 10 => exact ⟨ivs_g13_5_10, hpr_g13_5_10⟩
  | 11 => exact ⟨ivs_g13_5_11, hpr_g13_5_11⟩
  | 12 => exact ⟨ivs_g13_5_12, hpr_g13_5_12⟩
  | 13 => exact ⟨ivs_g13_5_13, hpr_g13_5_13⟩
  | 14 => exact ⟨ivs_g13_5_14, hpr_g13_5_14⟩
  | 15 => exact ⟨ivs_g13_5_15, hpr_g13_5_15⟩
  | 16 => exact ⟨ivs_g13_5_16, hpr_g13_5_16⟩
  | 17 => exact ⟨ivs_g13_5_17, hpr_g13_5_17⟩
  | 18 => exact ⟨ivs_g13_5_18, hpr_g13_5_18⟩
  | 19 => exact ⟨ivs_g13_5_19, hpr_g13_5_19⟩
  | 20 => exact ⟨ivs_g13_5_20, hpr_g13_5_20⟩
  | 21 => exact ⟨ivs_g13_5_21, hpr_g13_5_21⟩
  | 22 => exact ⟨ivs_g13_5_22, hpr_g13_5_22⟩
  | 23 => exact ⟨ivs_g13_5_23, hpr_g13_5_23⟩
  | 24 => exact ⟨ivs_g13_5_24, hpr_g13_5_24⟩
  | 25 => exact ⟨ivs_g13_5_25, hpr_g13_5_25⟩
  | 26 => exact ⟨ivs_g13_5_26, hpr_g13_5_26⟩
  | 27 => exact ⟨ivs_g13_5_27, hpr_g13_5_27⟩
  | 28 => exact ⟨ivs_g13_5_28, hpr_g13_5_28⟩
  | 29 => exact ⟨ivs_g13_5_29, hpr_g13_5_29⟩
  | 30 => exact ⟨ivs_g13_5_30, hpr_g13_5_30⟩
  | 31 => exact ⟨ivs_g13_5_31, hpr_g13_5_31⟩
  | 32 => exact ⟨ivs_g13_5_32, hpr_g13_5_32⟩
  | 33 => exact ⟨ivs_g13_5_33, hpr_g13_5_33⟩
  | 34 => exact ⟨ivs_g13_5_34, hpr_g13_5_34⟩
  | 35 => exact ⟨ivs_g13_5_35, hpr_g13_5_35⟩
  | 36 => exact ⟨ivs_g13_5_36, hpr_g13_5_36⟩
  | 37 => exact ⟨ivs_g13_5_37, hpr_g13_5_37⟩
  | 38 => exact ⟨ivs_g13_5_38, hpr_g13_5_38⟩
  | 39 => exact ⟨ivs_g13_5_39, hpr_g13_5_39⟩
  | 40 => exact ⟨ivs_g13_5_40, hpr_g13_5_40⟩
  | 41 => exact ⟨ivs_g13_5_41, hpr_g13_5_41⟩
  | 42 => exact ⟨ivs_g13_5_42, hpr_g13_5_42⟩
  | 43 => exact ⟨ivs_g13_5_43, hpr_g13_5_43⟩
  | 44 => exact ⟨ivs_g13_5_44, hpr_g13_5_44⟩
  | 45 => exact ⟨ivs_g13_5_45, hpr_g13_5_45⟩
  | 46 => exact ⟨ivs_g13_5_46, hpr_g13_5_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
