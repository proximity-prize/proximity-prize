import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup6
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

private abbrev pB_g10_4_0 := baseRank_90_43
private abbrev pT_g10_4_0 := tailRank_90_43
private theorem hpT_g10_4_0 : buildWUTables 90 43 = (pB_g10_4_0, pT_g10_4_0) := rank_eq_90_43
private abbrev pB_g10_4_2 := baseRank_83_39
private abbrev pT_g10_4_2 := tailRank_83_39
private theorem hpT_g10_4_2 : buildWUTables 83 39 = (pB_g10_4_2, pT_g10_4_2) := rank_eq_83_39
private abbrev pB_g10_4_11 := baseRank_78_39
private abbrev pT_g10_4_11 := tailRank_78_39
private theorem hpT_g10_4_11 : buildWUTables 78 39 = (pB_g10_4_11, pT_g10_4_11) := rank_eq_78_39
private abbrev pB_g10_4_12 := baseRank_67_34
private abbrev pT_g10_4_12 := tailRank_67_34
private theorem hpT_g10_4_12 : buildWUTables 67 34 = (pB_g10_4_12, pT_g10_4_12) := rank_eq_67_34
private abbrev pB_g10_4_16 := baseRank_74_34
private abbrev pT_g10_4_16 := tailRank_74_34
private theorem hpT_g10_4_16 : buildWUTables 74 34 = (pB_g10_4_16, pT_g10_4_16) := rank_eq_74_34
private abbrev pB_g10_4_20 := baseRank_64_30
private abbrev pT_g10_4_20 := tailRank_64_30
private theorem hpT_g10_4_20 : buildWUTables 64 30 = (pB_g10_4_20, pT_g10_4_20) := rank_eq_64_30
private abbrev pB_g10_4_21 := baseRank_81_38
private abbrev pT_g10_4_21 := tailRank_81_38
private theorem hpT_g10_4_21 : buildWUTables 81 38 = (pB_g10_4_21, pT_g10_4_21) := rank_eq_81_38
private abbrev pB_g10_4_22 := baseRank_64_32
private abbrev pT_g10_4_22 := tailRank_64_32
private theorem hpT_g10_4_22 : buildWUTables 64 32 = (pB_g10_4_22, pT_g10_4_22) := rank_eq_64_32
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (pB_g10_4_0, pT_g10_4_0)
  | 2 => (pB_g10_4_2, pT_g10_4_2)
  | 11 => (pB_g10_4_11, pT_g10_4_11)
  | 12 => (pB_g10_4_12, pT_g10_4_12)
  | 16 => (pB_g10_4_16, pT_g10_4_16)
  | 20 => (pB_g10_4_20, pT_g10_4_20)
  | 21 => (pB_g10_4_21, pT_g10_4_21)
  | 22 => (pB_g10_4_22, pT_g10_4_22)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g10_4_6_2 : statsWU 294 83 39 = (456300, 76272600, 24588540, 15261563100) := groupStats_294_83_39
private def ivs_g10_4_6 : List AQInterval := [⟨2, 254, 4, 762973, 2074901, 0, 0, 0⟩, ⟨2, 234, 2, 2074902, 4292586, 317013984920, 316450062114, 0⟩, ⟨2, 244, 2, 4292587, 6560000, 0, 0, 0⟩]
private def mask_g10_4_6 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_6 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (456300, 76272600, 24588540, 15261563100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_6 : checkProfileCanon true 6 10 4 ivs_g10_4_6 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_6) (mask := mask_g10_4_6) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_6 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_6_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_7_2 : statsWU 293 83 39 = (454500, 75743400, 24489400, 15105978300) := groupStats_293_83_39
private def ivs_g10_4_7 : List AQInterval := [⟨2, 249, 4, 894044, 1880292, 0, 0, 0⟩, ⟨2, 252, 3, 1880293, 3585151, 68496384724, 67643042793, 0⟩, ⟨2, 245, 2, 3585152, 6560000, 0, 0, 0⟩]
private def mask_g10_4_7 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (454500, 75743400, 24489400, 15105978300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_7 : checkProfileCanon true 7 10 4 ivs_g10_4_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_7) (mask := mask_g10_4_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_7_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_8_2 : statsWU 292 83 39 = (452700, 75216000, 24390260, 14951450100) := groupStats_292_83_39
private def ivs_g10_4_8 : List AQInterval := [⟨2, 249, 4, 1025115, 1617098, 0, 0, 0⟩, ⟨2, 244, 3, 1617099, 2909728, 142126304017, 140387976808, 0⟩, ⟨2, 246, 2, 2909729, 6560000, 0, 0, 0⟩]
private def mask_g10_4_8 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (452700, 75216000, 24390260, 14951450100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_8 : checkProfileCanon true 8 10 4 ivs_g10_4_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_8) (mask := mask_g10_4_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_8_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_9_0 : statsWU 296 90 43 = (532224, 90371248, 31071128, 18255177776) := groupStats_296_90_43
private def ivs_g10_4_9 : List AQInterval := [⟨0, 264, 4, 1156186, 2502508, 2530863372, 1246768917, 0⟩, ⟨0, 240, 2, 2502509, 4463778, 368647140816, 367929570168, 0⟩, ⟨0, 250, 2, 4463779, 6560000, 0, 0, 0⟩]
private def mask_g10_4_9 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (532224, 90371248, 31071128, 18255177776)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_9 : checkProfileCanon true 9 10 4 ivs_g10_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_9) (mask := mask_g10_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_9_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_10_0 : statsWU 295 90 43 = (530112, 89746096, 30944870, 18070132784) := groupStats_295_90_43
private def ivs_g10_4_10 : List AQInterval := [⟨0, 264, 4, 1287257, 2380925, 0, 0, 0⟩, ⟨0, 264, 3, 2380926, 4070794, 90209771285, 88975368893, 0⟩, ⟨0, 250, 2, 4070795, 6560000, 0, 0, 0⟩]
private def mask_g10_4_10 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (530112, 89746096, 30944870, 18070132784)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_10 : checkProfileCanon true 10 10 4 ivs_g10_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_10) (mask := mask_g10_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_10_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_11_11 : statsWU 273 78 39 = (376000, 58442800, 19064500, 10864271600) := groupStats_273_78_39
private def ivs_g10_4_11 : List AQInterval := [⟨11, 239, 3, 1418328, 2929705, 64678838773, 63396309147, 0⟩, ⟨11, 238, 2, 2929706, 5699245, 92705228784, 92277881096, 0⟩, ⟨11, 249, 2, 5699246, 6560000, 0, 0, 0⟩]
private def mask_g10_4_11 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (376000, 58442800, 19064500, 10864271600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_11 : checkProfileCanon true 11 10 4 ivs_g10_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_11) (mask := mask_g10_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_11_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_12_11 : statsWU 272 78 39 = (374400, 58006000, 18981560, 10745025200) := groupStats_272_78_39
private def ivs_g10_4_12 : List AQInterval := [⟨11, 242, 3, 1549399, 3169593, 46129403895, 45118777786, 0⟩, ⟨11, 206, 1, 3169594, 6560000, 249189004549, 249006699294, 0⟩]
private def mask_g10_4_12 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (374400, 58006000, 18981560, 10745025200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_12 : checkProfileCanon true 12 10 4 ivs_g10_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_12) (mask := mask_g10_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_12_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_13_11 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) := groupStats_271_78_39
private def ivs_g10_4_13 : List AQInterval := [⟨11, 245, 3, 1680470, 3355714, 32149119697, 31322536520, 0⟩, ⟨11, 206, 1, 3355715, 6560000, 230676100230, 230518578804, 0⟩]
private def mask_g10_4_13 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (372800, 57570800, 18898620, 10626650800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_13 : checkProfileCanon true 13 10 4 ivs_g10_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_13) (mask := mask_g10_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_13_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_14_11 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) := groupStats_270_78_39
private def ivs_g10_4_14 : List AQInterval := [⟨11, 248, 3, 1811541, 3512318, 20747647673, 20054760135, 0⟩, ⟨11, 206, 1, 3512319, 6560000, 231931325915, 231787872426, 0⟩]
private def mask_g10_4_14 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (371200, 57137200, 18815680, 10509145200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_14 : checkProfileCanon true 14 10 4 ivs_g10_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_14) (mask := mask_g10_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_14_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_15_2 : statsWU 285 83 39 = (440100, 71574600, 23696280, 13899035100) := groupStats_285_83_39
private def ivs_g10_4_15 : List AQInterval := [⟨2, 258, 3, 1942612, 3331593, 117867412337, 116411710930, 0⟩, ⟨2, 251, 2, 3331594, 5702588, 187148355201, 186577517670, 0⟩, ⟨2, 260, 2, 5702589, 6560000, 0, 0, 0⟩]
private def mask_g10_4_15 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (440100, 71574600, 23696280, 13899035100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_15 : checkProfileCanon true 15 10 4 ivs_g10_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_15) (mask := mask_g10_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_15_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_16_2 : statsWU 284 83 39 = (438300, 71061600, 23597140, 13752830100) := groupStats_284_83_39
private def ivs_g10_4_16 : List AQInterval := [⟨2, 262, 3, 2073683, 3577972, 91308566023, 90144234253, 0⟩, ⟨2, 256, 2, 3577973, 6153498, 163905731231, 163308881839, 0⟩, ⟨2, 265, 2, 6153499, 6560000, 0, 0, 0⟩]
private def mask_g10_4_16 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (438300, 71061600, 23597140, 13752830100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_16 : checkProfileCanon true 16 10 4 ivs_g10_4_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_16) (mask := mask_g10_4_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_16_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_17_2 : statsWU 283 83 39 = (436500, 70550400, 23498000, 13607649300) := groupStats_283_83_39
private def ivs_g10_4_17 : List AQInterval := [⟨2, 265, 3, 2204754, 3772100, 64843115206, 63881755418, 0⟩, ⟨2, 259, 2, 3772101, 6446504, 137516941413, 136989280199, 0⟩, ⟨2, 269, 2, 6446505, 6560000, 0, 0, 0⟩]
private def mask_g10_4_17 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (436500, 70550400, 23498000, 13607649300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_17 : checkProfileCanon true 17 10 4 ivs_g10_4_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_17) (mask := mask_g10_4_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_17_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_18_2 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) := groupStats_282_83_39
private def ivs_g10_4_18 : List AQInterval := [⟨2, 268, 3, 2335825, 3937263, 43005970688, 42194145360, 0⟩, ⟨2, 258, 2, 3937264, 6560000, 60717468930, 60285146261, 0⟩]
private def mask_g10_4_18 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (434700, 70041000, 23398860, 13463489100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_18 : checkProfileCanon true 18 10 4 ivs_g10_4_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_18) (mask := mask_g10_4_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_18_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_19_2 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) := groupStats_281_83_39
private def ivs_g10_4_19 : List AQInterval := [⟨2, 271, 3, 2466896, 4082600, 24109196335, 23412786630, 0⟩, ⟨2, 257, 2, 4082601, 6560000, 4740143540, 4326099991, 0⟩]
private def mask_g10_4_19 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (432900, 69533400, 23299720, 13320345900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_19 : checkProfileCanon true 19 10 4 ivs_g10_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_19) (mask := mask_g10_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_19_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_20_2 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) := groupStats_280_83_39
private def ivs_g10_4_20 : List AQInterval := [⟨2, 273, 3, 2597967, 4206902, 331236562, 0, 0⟩, ⟨2, 257, 2, 4206903, 6560000, 0, 0, 0⟩]
private def mask_g10_4_20 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (431100, 69027600, 23200580, 13178216100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_20 : checkProfileCanon true 20 10 4 ivs_g10_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_20) (mask := mask_g10_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_20_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_21_2 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) := groupStats_279_83_39
private def ivs_g10_4_21 : List AQInterval := [⟨2, 277, 3, 2729038, 4243888, 103928197, 0, 0⟩, ⟨2, 258, 2, 4243889, 6560000, 0, 0, 0⟩]
private def mask_g10_4_21 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (429300, 68523600, 23101440, 13037096100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_21 : checkProfileCanon true 21 10 4 ivs_g10_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_21) (mask := mask_g10_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_21_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_22_2 : statsWU 278 83 39 = (427500, 68021400, 23002300, 12896982300) := groupStats_278_83_39
private def ivs_g10_4_22 : List AQInterval := [⟨2, 275, 3, 2860109, 4038700, 0, 0, 0⟩, ⟨2, 260, 2, 4038701, 6385113, 117405877705, 116765787852, 0⟩, ⟨2, 268, 2, 6385114, 6560000, 0, 0, 0⟩]
private def mask_g10_4_22 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (427500, 68021400, 23002300, 12896982300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_22 : checkProfileCanon true 22 10 4 ivs_g10_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_22) (mask := mask_g10_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_22_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_23_0 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) := groupStats_282_90_43
private def ivs_g10_4_23 : List AQInterval := [⟨0, 281, 3, 2991180, 4519629, 15583618137, 14769208650, 0⟩, ⟨0, 261, 2, 4519630, 6560000, 0, 0, 0⟩]
private def mask_g10_4_23 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (502656, 81811312, 29303516, 15776595824)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_23 : checkProfileCanon true 23 10 4 ivs_g10_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_23) (mask := mask_g10_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_23_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_24_0 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) := groupStats_281_90_43
private def ivs_g10_4_24 : List AQInterval := [⟨0, 285, 3, 3122251, 4659467, 3677378357, 2859426024, 0⟩, ⟨0, 261, 2, 4659468, 6560000, 0, 0, 0⟩]
private def mask_g10_4_24 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (500544, 81215728, 29177258, 15608641136)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_24 : checkProfileCanon true 24 10 4 ivs_g10_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_24) (mask := mask_g10_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_24_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_25_0 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) := groupStats_280_90_43
private def ivs_g10_4_25 : List AQInterval := [⟨0, 289, 3, 3253322, 4706487, 0, 0, 0⟩, ⟨0, 261, 2, 4706488, 6560000, 0, 0, 0⟩]
private def mask_g10_4_25 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (498432, 80622256, 29051000, 15441875504)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_25 : checkProfileCanon true 25 10 4 ivs_g10_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_25) (mask := mask_g10_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_25_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_26_0 : statsWU 279 90 43 = (496320, 80030896, 28924742, 15276294704) := groupStats_279_90_43
private def ivs_g10_4_26 : List AQInterval := [⟨0, 285, 3, 3384393, 4375679, 0, 0, 0⟩, ⟨0, 265, 2, 4375680, 6560000, 128353051381, 127679539695, 0⟩]
private def mask_g10_4_26 (i : Nat) : Bool := (i == 0)
private def pSt_g10_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (496320, 80030896, 28924742, 15276294704)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_26 : checkProfileCanon true 26 10 4 ivs_g10_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_26) (mask := mask_g10_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_0.symm)
    (by intro i hi; unfold mask_g10_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_26_0.symm)
    (by decide +kernel)

private theorem hst_g10_4_27_20 : statsWU 228 64 30 = (213745, 27688115, 8871425, 4297321525) := groupStats_228_64_30
private def ivs_g10_4_27 : List AQInterval := [⟨20, 226, 2, 3515464, 5873487, 24067502981, 23389475004, 0⟩, ⟨20, 232, 2, 5873488, 6560000, 0, 0, 0⟩]
private def mask_g10_4_27 (i : Nat) : Bool := (i == 20)
private def pSt_g10_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (213745, 27688115, 8871425, 4297321525)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_27 : checkProfileCanon true 27 10 4 ivs_g10_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_27) (mask := mask_g10_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_27_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_28_20 : statsWU 227 64 30 = (212660, 27440735, 8825390, 4240918885) := groupStats_227_64_30
private def ivs_g10_4_28 : List AQInterval := [⟨20, 228, 2, 3646535, 6067673, 12308557567, 11933494686, 0⟩, ⟨20, 233, 2, 6067674, 6560000, 0, 0, 0⟩]
private def mask_g10_4_28 (i : Nat) : Bool := (i == 20)
private def pSt_g10_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (212660, 27440735, 8825390, 4240918885)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_28 : checkProfileCanon true 28 10 4 ivs_g10_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_28) (mask := mask_g10_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_28_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_29_20 : statsWU 226 64 30 = (211575, 27194440, 8779355, 4185009920) := groupStats_226_64_30
private def ivs_g10_4_29 : List AQInterval := [⟨20, 230, 2, 3777606, 6171835, 5030183334, 4692826094, 0⟩, ⟨20, 236, 2, 6171836, 6560000, 0, 0, 0⟩]
private def mask_g10_4_29 (i : Nat) : Bool := (i == 20)
private def pSt_g10_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (211575, 27194440, 8779355, 4185009920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_29 : checkProfileCanon true 29 10 4 ivs_g10_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_29) (mask := mask_g10_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_29_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_30_20 : statsWU 225 64 30 = (210490, 26949230, 8733320, 4129592460) := groupStats_225_64_30
private def ivs_g10_4_30 : List AQInterval := [⟨20, 232, 2, 3908677, 6210734, 0, 0, 0⟩, ⟨20, 198, 1, 6210735, 6560000, 0, 0, 0⟩]
private def mask_g10_4_30 (i : Nat) : Bool := (i == 20)
private def pSt_g10_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 20 => (210490, 26949230, 8733320, 4129592460)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_30 : checkProfileCanon true 30 10 4 ivs_g10_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_30) (mask := mask_g10_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_30_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_31_22 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) := groupStats_228_64_32
private def ivs_g10_4_31 : List AQInterval := [⟨22, 234, 2, 4039748, 5801917, 0, 0, 0⟩, ⟨22, 199, 1, 5801918, 6560000, 5003083435, 4921286917, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 22)
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 22 => (214533, 27790554, 8921264, 4313187054)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_22.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_31_22.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_12 : statsWU 237 67 34 = (243355, 32795805, 10593380, 5291878235) := groupStats_237_67_34
private theorem hst_g10_4_32_20 : statsWU 223 64 30 = (208320, 26462065, 8641250, 4020223375) := groupStats_223_64_30
private def ivs_g10_4_32 : List AQInterval := [⟨20, 233, 2, 4170819, 4182519, 0, 0, 0⟩, ⟨12, 243, 2, 4182520, 6311781, 15629885025, 15202356837, 0⟩, ⟨12, 245, 2, 6311782, 6560000, 0, 0, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 12) || ((i == 20))
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 12 => (243355, 32795805, 10593380, 5291878235)
  | 20 => (208320, 26462065, 8641250, 4020223375)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_12.symm | inr hi => subst hi; exact hpT_g10_4_20.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_32_12.symm | inr hi => subst hi; exact hst_g10_4_32_20.symm)
    (by decide +kernel)

private theorem hst_g10_4_33_16 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) := groupStats_234_74_34
private def ivs_g10_4_33 : List AQInterval := [⟨16, 240, 2, 4301890, 6560000, 36830114239, 36294976588, 0⟩]
private def mask_g10_4_33 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (284130, 38325980, 13582030, 6132251510)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_33 : checkProfileCanon true 33 10 4 ivs_g10_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_33) (mask := mask_g10_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_33_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_34_16 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) := groupStats_233_74_34
private def ivs_g10_4_34 : List AQInterval := [⟨16, 240, 2, 4432961, 6560000, 21949493443, 20809170012, 0⟩]
private def mask_g10_4_34 (i : Nat) : Bool := (i == 16)
private def pSt_g10_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 16 => (282695, 37990190, 13511680, 6053676650)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_34 : checkProfileCanon true 34 10 4 ivs_g10_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_34) (mask := mask_g10_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_16.symm)
    (by intro i hi; unfold mask_g10_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_34_16.symm)
    (by decide +kernel)

private theorem hst_g10_4_35_21 : statsWU 239 81 38 = (342342, 47595262, 17904224, 7801610960) := groupStats_239_81_38
private def ivs_g10_4_35 : List AQInterval := [⟨21, 252, 2, 4564032, 5786786, 44079473167, 42926504954, 0⟩, ⟨21, 258, 2, 5786787, 6560000, 0, 0, 0⟩]
private def mask_g10_4_35 (i : Nat) : Bool := (i == 21)
private def pSt_g10_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 21 => (342342, 47595262, 17904224, 7801610960)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_35 : checkProfileCanon true 35 10 4 ivs_g10_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_35) (mask := mask_g10_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_21.symm)
    (by intro i hi; unfold mask_g10_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_35_21.symm)
    (by decide +kernel)

private theorem hst_g10_4_36_11 : statsWU 248 78 39 = (336000, 48002800, 16991000, 8137351600) := groupStats_248_78_39
private def ivs_g10_4_36 : List AQInterval := [⟨11, 260, 2, 4695103, 6486079, 33941717003, 33061699197, 0⟩, ⟨11, 258, 2, 6486080, 6560000, 0, 0, 0⟩]
private def mask_g10_4_36 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (336000, 48002800, 16991000, 8137351600)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_36 : checkProfileCanon true 36 10 4 ivs_g10_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_36) (mask := mask_g10_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_36_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_37_11 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) := groupStats_247_78_39
private def ivs_g10_4_37 : List AQInterval := [⟨11, 259, 2, 4826174, 6560000, 12331530906, 11898784738, 0⟩]
private def mask_g10_4_37 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (334400, 47606000, 16908060, 8038945200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_37 : checkProfileCanon true 37 10 4 ivs_g10_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_37) (mask := mask_g10_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_37_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_38_11 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) := groupStats_246_78_39
private def ivs_g10_4_38 : List AQInterval := [⟨11, 259, 2, 4957245, 6560000, 162415381, 0, 0⟩]
private def mask_g10_4_38 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (332800, 47210800, 16825120, 7941330800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_38 : checkProfileCanon true 38 10 4 ivs_g10_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_38) (mask := mask_g10_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_38_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_39_11 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) := groupStats_245_78_39
private def ivs_g10_4_39 : List AQInterval := [⟨11, 260, 2, 5088316, 6560000, 0, 0, 0⟩]
private def mask_g10_4_39 (i : Nat) : Bool := (i == 11)
private def pSt_g10_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 11 => (331200, 46817200, 16742180, 7844505200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_39 : checkProfileCanon true 39 10 4 ivs_g10_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_39) (mask := mask_g10_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_11.symm)
    (by intro i hi; unfold mask_g10_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_39_11.symm)
    (by decide +kernel)

private theorem hst_g10_4_40_2 : statsWU 260 83 39 = (395100, 59289600, 21217780, 10542890100) := groupStats_260_83_39
private def ivs_g10_4_40 : List AQInterval := [⟨2, 272, 2, 5219387, 6560000, 53809826862, 53036891497, 0⟩]
private def mask_g10_4_40 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (395100, 59289600, 21217780, 10542890100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_40 : checkProfileCanon true 40 10 4 ivs_g10_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_40) (mask := mask_g10_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_40_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_41_2 : statsWU 259 83 39 = (393300, 58821600, 21118640, 10421210100) := groupStats_259_83_39
private def ivs_g10_4_41 : List AQInterval := [⟨2, 271, 2, 5350458, 6560000, 35335441714, 34794983654, 0⟩]
private def mask_g10_4_41 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (393300, 58821600, 21118640, 10421210100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_41 : checkProfileCanon true 41 10 4 ivs_g10_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_41) (mask := mask_g10_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_41_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_42_2 : statsWU 258 83 39 = (391500, 58355400, 21019500, 10300464300) := groupStats_258_83_39
private def ivs_g10_4_42 : List AQInterval := [⟨2, 272, 2, 5481529, 6560000, 10620208295, 10205989138, 0⟩]
private def mask_g10_4_42 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (391500, 58355400, 21019500, 10300464300)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_42 : checkProfileCanon true 42 10 4 ivs_g10_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_42) (mask := mask_g10_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_42_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_43_2 : statsWU 257 83 39 = (389700, 57891000, 20920360, 10180649100) := groupStats_257_83_39
private def ivs_g10_4_43 : List AQInterval := [⟨2, 272, 2, 5612600, 6560000, 2269920532, 1902044686, 0⟩]
private def mask_g10_4_43 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (389700, 57891000, 20920360, 10180649100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_43 : checkProfileCanon true 43 10 4 ivs_g10_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_43) (mask := mask_g10_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_43_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_44_2 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) := groupStats_256_83_39
private def ivs_g10_4_44 : List AQInterval := [⟨2, 273, 2, 5743671, 6560000, 0, 0, 0⟩]
private def mask_g10_4_44 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (387900, 57428400, 20821220, 10061760900)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_44 : checkProfileCanon true 44 10 4 ivs_g10_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_44) (mask := mask_g10_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_44_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_45_2 : statsWU 255 83 39 = (386100, 56967600, 20722080, 9943796100) := groupStats_255_83_39
private def ivs_g10_4_45 : List AQInterval := [⟨2, 274, 2, 5874742, 6560000, 0, 0, 0⟩]
private def mask_g10_4_45 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (386100, 56967600, 20722080, 9943796100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_45 : checkProfileCanon true 45 10 4 ivs_g10_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_45) (mask := mask_g10_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_45_2.symm)
    (by decide +kernel)

private theorem hst_g10_4_46_2 : statsWU 254 83 39 = (384300, 56508600, 20622940, 9826751100) := groupStats_254_83_39
private def ivs_g10_4_46 : List AQInterval := [⟨2, 276, 2, 6005813, 6560000, 0, 0, 0⟩]
private def mask_g10_4_46 (i : Nat) : Bool := (i == 2)
private def pSt_g10_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 2 => (384300, 56508600, 20622940, 9826751100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_46 : checkProfileCanon true 46 10 4 ivs_g10_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_46) (mask := mask_g10_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g10_4_2.symm)
    (by intro i hi; unfold mask_g10_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g10_4_46_2.symm)
    (by decide +kernel)

theorem groupHi_10_4_ok (d : Nat) (hd1 : 6 ≤ d) (hd2 : d ≤ 46) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 10 4 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => exact ⟨ivs_g10_4_6, hpr_g10_4_6⟩
  | 7 => exact ⟨ivs_g10_4_7, hpr_g10_4_7⟩
  | 8 => exact ⟨ivs_g10_4_8, hpr_g10_4_8⟩
  | 9 => exact ⟨ivs_g10_4_9, hpr_g10_4_9⟩
  | 10 => exact ⟨ivs_g10_4_10, hpr_g10_4_10⟩
  | 11 => exact ⟨ivs_g10_4_11, hpr_g10_4_11⟩
  | 12 => exact ⟨ivs_g10_4_12, hpr_g10_4_12⟩
  | 13 => exact ⟨ivs_g10_4_13, hpr_g10_4_13⟩
  | 14 => exact ⟨ivs_g10_4_14, hpr_g10_4_14⟩
  | 15 => exact ⟨ivs_g10_4_15, hpr_g10_4_15⟩
  | 16 => exact ⟨ivs_g10_4_16, hpr_g10_4_16⟩
  | 17 => exact ⟨ivs_g10_4_17, hpr_g10_4_17⟩
  | 18 => exact ⟨ivs_g10_4_18, hpr_g10_4_18⟩
  | 19 => exact ⟨ivs_g10_4_19, hpr_g10_4_19⟩
  | 20 => exact ⟨ivs_g10_4_20, hpr_g10_4_20⟩
  | 21 => exact ⟨ivs_g10_4_21, hpr_g10_4_21⟩
  | 22 => exact ⟨ivs_g10_4_22, hpr_g10_4_22⟩
  | 23 => exact ⟨ivs_g10_4_23, hpr_g10_4_23⟩
  | 24 => exact ⟨ivs_g10_4_24, hpr_g10_4_24⟩
  | 25 => exact ⟨ivs_g10_4_25, hpr_g10_4_25⟩
  | 26 => exact ⟨ivs_g10_4_26, hpr_g10_4_26⟩
  | 27 => exact ⟨ivs_g10_4_27, hpr_g10_4_27⟩
  | 28 => exact ⟨ivs_g10_4_28, hpr_g10_4_28⟩
  | 29 => exact ⟨ivs_g10_4_29, hpr_g10_4_29⟩
  | 30 => exact ⟨ivs_g10_4_30, hpr_g10_4_30⟩
  | 31 => exact ⟨ivs_g10_4_31, hpr_g10_4_31⟩
  | 32 => exact ⟨ivs_g10_4_32, hpr_g10_4_32⟩
  | 33 => exact ⟨ivs_g10_4_33, hpr_g10_4_33⟩
  | 34 => exact ⟨ivs_g10_4_34, hpr_g10_4_34⟩
  | 35 => exact ⟨ivs_g10_4_35, hpr_g10_4_35⟩
  | 36 => exact ⟨ivs_g10_4_36, hpr_g10_4_36⟩
  | 37 => exact ⟨ivs_g10_4_37, hpr_g10_4_37⟩
  | 38 => exact ⟨ivs_g10_4_38, hpr_g10_4_38⟩
  | 39 => exact ⟨ivs_g10_4_39, hpr_g10_4_39⟩
  | 40 => exact ⟨ivs_g10_4_40, hpr_g10_4_40⟩
  | 41 => exact ⟨ivs_g10_4_41, hpr_g10_4_41⟩
  | 42 => exact ⟨ivs_g10_4_42, hpr_g10_4_42⟩
  | 43 => exact ⟨ivs_g10_4_43, hpr_g10_4_43⟩
  | 44 => exact ⟨ivs_g10_4_44, hpr_g10_4_44⟩
  | 45 => exact ⟨ivs_g10_4_45, hpr_g10_4_45⟩
  | 46 => exact ⟨ivs_g10_4_46, hpr_g10_4_46⟩
  | _ + 47 => omega

end Koala7000.Anchor25QCert
