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
private abbrev pB_g10_4_34 := baseRank_70_32
private abbrev pT_g10_4_34 := tailRank_70_32
private theorem hpT_g10_4_34 : buildWUTables 70 32 = (pB_g10_4_34, pT_g10_4_34) := rank_eq_70_32
private def pTbl_g10_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 34 => (pB_g10_4_34, pT_g10_4_34)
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
private def ivs_g10_4_6 : List AQInterval := [⟨2, 253, 4, 763162, 2066621, 0, 0, 0⟩, ⟨2, 233, 2, 2066622, 4176779, 320063281920, 319738496220, 0⟩, ⟨2, 234, 2, 4176780, 5568784, 0, 0, 0⟩, ⟨2, 244, 2, 5568785, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_7 : List AQInterval := [⟨2, 249, 4, 894233, 1868122, 0, 0, 0⟩, ⟨2, 252, 3, 1868123, 3554999, 79928465778, 79468263378, 0⟩, ⟨2, 252, 3, 3555000, 3724528, 0, 0, 0⟩, ⟨2, 245, 2, 3724529, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_8 : List AQInterval := [⟨2, 249, 4, 1025304, 1604920, 0, 0, 0⟩, ⟨2, 243, 3, 1604921, 2733500, 177109245748, 176629034945, 0⟩, ⟨2, 244, 3, 2733501, 3197152, 0, 0, 0⟩, ⟨2, 246, 2, 3197153, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_9 : List AQInterval := [⟨0, 263, 4, 1156375, 2476680, 0, 0, 0⟩, ⟨0, 264, 4, 2476681, 2504121, 0, 0, 0⟩, ⟨0, 240, 2, 2504122, 4436075, 375144773169, 374769979761, 0⟩, ⟨0, 240, 2, 4436076, 5653363, 0, 0, 0⟩, ⟨0, 250, 2, 5653364, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_10 : List AQInterval := [⟨0, 264, 4, 1287446, 2368168, 0, 0, 0⟩, ⟨0, 264, 3, 2368169, 4015768, 113496271120, 112954624964, 0⟩, ⟨0, 264, 3, 4015769, 4236301, 0, 0, 0⟩, ⟨0, 250, 2, 4236302, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_11 : List AQInterval := [⟨11, 237, 3, 1418517, 2549558, 81736963018, 81309056171, 0⟩, ⟨11, 239, 3, 2549559, 3369205, 0, 0, 0⟩, ⟨11, 238, 2, 3369206, 6364586, 0, 0, 0⟩, ⟨11, 241, 2, 6364587, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_12 : List AQInterval := [⟨11, 241, 3, 1549588, 2788788, 69750957156, 69323102316, 0⟩, ⟨11, 242, 3, 2788789, 3479554, 0, 0, 0⟩, ⟨11, 206, 1, 3479555, 6560000, 243535710568, 243372464168, 0⟩]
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
private def ivs_g10_4_13 : List AQInterval := [⟨11, 242, 3, 1680659, 3273020, 25069004556, 24668836893, 0⟩, ⟨11, 245, 3, 3273021, 3579422, 0, 0, 0⟩, ⟨11, 206, 1, 3579423, 6560000, 243535710568, 243372464168, 0⟩]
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
private def ivs_g10_4_14 : List AQInterval := [⟨11, 249, 3, 1811730, 3442787, 30762963018, 30345174510, 0⟩, ⟨11, 248, 3, 3442788, 3666891, 0, 0, 0⟩, ⟨11, 206, 1, 3666892, 6560000, 234783712592, 234623006992, 0⟩]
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
private def ivs_g10_4_15 : List AQInterval := [⟨2, 257, 3, 1942801, 3076374, 144177992936, 143680901296, 0⟩, ⟨2, 258, 3, 3076375, 3752514, 0, 0, 0⟩, ⟨2, 251, 2, 3752515, 6341739, 0, 0, 0⟩, ⟨2, 254, 2, 6341740, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_16 : List AQInterval := [⟨2, 262, 3, 2073872, 3314329, 124517179913, 124017357310, 0⟩, ⟨2, 262, 3, 3314330, 3919207, 0, 0, 0⟩, ⟨2, 256, 2, 3919208, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_17 : List AQInterval := [⟨2, 265, 3, 2204943, 3720473, 73733199478, 73247444570, 0⟩, ⟨2, 265, 3, 3720474, 4021744, 0, 0, 0⟩, ⟨2, 258, 2, 4021745, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_18 : List AQInterval := [⟨2, 268, 3, 2336014, 3892273, 50693199478, 50210302970, 0⟩, ⟨2, 268, 3, 3892274, 4112738, 0, 0, 0⟩, ⟨2, 258, 2, 4112739, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_19 : List AQInterval := [⟨2, 271, 3, 2467085, 4058297, 27653199478, 27173161370, 0⟩, ⟨2, 271, 3, 4058298, 4189014, 0, 0, 0⟩, ⟨2, 257, 2, 4189015, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_20 : List AQInterval := [⟨2, 273, 3, 2598156, 4190134, 2875606039, 2401246619, 0⟩, ⟨2, 257, 2, 4190135, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_21 : List AQInterval := [⟨2, 276, 3, 2729227, 4210516, 0, 0, 0⟩, ⟨2, 258, 2, 4210517, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_22 : List AQInterval := [⟨2, 275, 3, 2860298, 4018052, 0, 0, 0⟩, ⟨2, 260, 2, 4018053, 6267002, 144629659497, 144317736597, 0⟩, ⟨2, 260, 2, 6267003, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_23 : List AQInterval := [⟨0, 280, 3, 2991369, 4476642, 13637040740, 13095722506, 0⟩, ⟨0, 281, 3, 4476643, 4569106, 0, 0, 0⟩, ⟨0, 261, 2, 4569107, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_24 : List AQInterval := [⟨0, 284, 3, 3122440, 4626994, 0, 0, 0⟩, ⟨0, 285, 3, 4626995, 4667390, 0, 0, 0⟩, ⟨0, 261, 2, 4667391, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_25 : List AQInterval := [⟨0, 288, 3, 3253511, 4669459, 0, 0, 0⟩, ⟨0, 261, 2, 4669460, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_26 : List AQInterval := [⟨0, 284, 3, 3384582, 4323004, 0, 0, 0⟩, ⟨0, 265, 2, 4323005, 6343399, 191173547358, 190811330910, 0⟩, ⟨0, 265, 2, 6343400, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_27 : List AQInterval := [⟨20, 226, 2, 3515653, 5627863, 34463568110, 34287832090, 0⟩, ⟨20, 226, 2, 5627864, 6228781, 0, 0, 0⟩, ⟨20, 232, 2, 6228782, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_28 : List AQInterval := [⟨20, 229, 2, 3646724, 5822634, 25298765261, 25123035196, 0⟩, ⟨20, 228, 2, 5822635, 6254038, 0, 0, 0⟩, ⟨20, 233, 2, 6254039, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_29 : List AQInterval := [⟨20, 231, 2, 3777795, 5985311, 14882765261, 14708327431, 0⟩, ⟨20, 230, 2, 5985312, 6253983, 0, 0, 0⟩, ⟨20, 236, 2, 6253984, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_30 : List AQInterval := [⟨20, 231, 2, 3908866, 6143516, 0, 0, 0⟩, ⟨20, 198, 1, 6143517, 6560000, 93855817755, 93771822480, 0⟩]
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
private theorem hst_g10_4_31_34 : statsWU 224 70 32 = (244530, 31526781, 11054362, 4826786679) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 70 32 = (45045, 2202486, 1808147, 116746344)) (by decide +kernel : tailPlate 70 32 = (1287, 59653)) (by decide +kernel)
private def ivs_g10_4_31 : List AQInterval := [⟨34, 235, 2, 4039937, 6343323, 39305099330, 39101456989, 0⟩, ⟨22, 196, 1, 6343324, 6560000, 79075021068, 78994174797, 0⟩]
private def mask_g10_4_31 (i : Nat) : Bool := (i == 22) || (((i == 34)))
private def pSt_g10_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 22 => (214533, 27790554, 8921264, 4313187054)
  | 34 => (244530, 31526781, 11054362, 4826786679)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_31 : checkProfileCanon true 31 10 4 ivs_g10_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_31) (mask := mask_g10_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g10_4_22.symm | inr hi => subst hi; exact hpT_g10_4_34.symm)
    (by intro i hi; unfold mask_g10_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g10_4_31_22.symm | inr hi => subst hi; exact hst_g10_4_31_34.symm)
    (by decide +kernel)

private theorem hst_g10_4_32_34 : statsWU 223 70 32 = (243243, 31238493, 10994709, 4762210167) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 70 32 = (45045, 2202486, 1808147, 116746344)) (by decide +kernel : tailPlate 70 32 = (1287, 59653)) (by decide +kernel)
private def ivs_g10_4_32 : List AQInterval := [⟨34, 231, 2, 4171008, 6560000, 1308325541, 1119802945, 0⟩]
private def mask_g10_4_32 (i : Nat) : Bool := (i == 34)
private def pSt_g10_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 34 => (243243, 31238493, 10994709, 4762210167)
  | _ => (0, 0, 0, 0)
private theorem hpr_g10_4_32 : checkProfileCanon true 32 10 4 ivs_g10_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g10_4) (ySt := yStLit) (pSt := pSt_g10_4_32) (mask := mask_g10_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hpT_g10_4_34.symm)
    (by intro i hi; unfold mask_g10_4_32 at hi; simp only [beq_iff_eq] at hi; subst hi; exact hst_g10_4_32_34.symm)
    (by decide +kernel)

private theorem hst_g10_4_33_16 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) := groupStats_234_74_34
private def ivs_g10_4_33 : List AQInterval := [⟨16, 242, 2, 4302079, 6560000, 41157844767, 40932311052, 0⟩]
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
private def ivs_g10_4_34 : List AQInterval := [⟨16, 242, 2, 4433150, 6560000, 40981844767, 40756332887, 0⟩]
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
private def ivs_g10_4_35 : List AQInterval := [⟨21, 252, 2, 4564221, 5682775, 52865330019, 52588853661, 0⟩, ⟨21, 252, 2, 5682776, 6125922, 0, 0, 0⟩, ⟨21, 258, 2, 6125923, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_36 : List AQInterval := [⟨11, 260, 2, 4695292, 6403418, 39359338366, 39088856708, 0⟩, ⟨11, 260, 2, 6403419, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_37 : List AQInterval := [⟨11, 262, 2, 4826363, 6382533, 42061330391, 41787146311, 0⟩, ⟨11, 259, 2, 6382534, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_38 : List AQInterval := [⟨11, 261, 2, 4957434, 6560000, 3203358437, 2948021932, 0⟩]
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
private def ivs_g10_4_39 : List AQInterval := [⟨11, 260, 2, 5088505, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_40 : List AQInterval := [⟨2, 272, 2, 5219576, 6560000, 63887250549, 63581792397, 0⟩]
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
private def ivs_g10_4_41 : List AQInterval := [⟨2, 273, 2, 5350647, 6560000, 66613646082, 66306076287, 0⟩]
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
private def ivs_g10_4_42 : List AQInterval := [⟨2, 272, 2, 5481718, 6560000, 40770459497, 40471421629, 0⟩]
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
private def ivs_g10_4_43 : List AQInterval := [⟨2, 272, 2, 5612789, 6560000, 17727268460, 17434647700, 0⟩]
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
private def ivs_g10_4_44 : List AQInterval := [⟨2, 273, 2, 5743860, 6560000, 0, 0, 0⟩]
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
private def ivs_g10_4_45 : List AQInterval := [⟨2, 274, 2, 5874931, 6560000, 399268460, 108797455, 0⟩]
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
private def ivs_g10_4_46 : List AQInterval := [⟨2, 276, 2, 6006002, 6560000, 0, 0, 0⟩]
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
