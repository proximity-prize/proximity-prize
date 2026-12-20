import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup48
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

private abbrev pB_g13_4_5 := baseRank_75_39
private abbrev pT_g13_4_5 := tailRank_75_39
private theorem hpT_g13_4_5 : buildWUTables 75 39 = (pB_g13_4_5, pT_g13_4_5) := rank_eq_75_39
private abbrev pB_g13_4_14 := baseRank_66_32
private abbrev pT_g13_4_14 := tailRank_66_32
private theorem hpT_g13_4_14 : buildWUTables 66 32 = (pB_g13_4_14, pT_g13_4_14) := rank_eq_66_32
private abbrev pB_g13_4_36 := baseRank_87_43
private abbrev pT_g13_4_36 := tailRank_87_43
private theorem hpT_g13_4_36 : buildWUTables 87 43 = (pB_g13_4_36, pT_g13_4_36) := rank_eq_87_43
private abbrev pB_g13_4_42 := baseRank_90_43
private abbrev pT_g13_4_42 := tailRank_90_43
private theorem hpT_g13_4_42 : buildWUTables 90 43 = (pB_g13_4_42, pT_g13_4_42) := rank_eq_90_43
private abbrev pB_g13_4_49 := baseRank_105_50
private abbrev pT_g13_4_49 := tailRank_105_50
private theorem hpT_g13_4_49 : buildWUTables 105 50 = (pB_g13_4_49, pT_g13_4_49) := rank_eq_105_50
private abbrev pB_g13_4_51 := baseRank_80_39
private abbrev pT_g13_4_51 := tailRank_80_39
private theorem hpT_g13_4_51 : buildWUTables 80 39 = (pB_g13_4_51, pT_g13_4_51) := rank_eq_80_39
private abbrev pB_g13_4_55 := baseRank_58_27
private abbrev pT_g13_4_55 := tailRank_58_27
private theorem hpT_g13_4_55 : buildWUTables 58 27 = (pB_g13_4_55, pT_g13_4_55) := rank_eq_58_27
private abbrev pB_g13_4_61 := baseRank_109_51
private abbrev pT_g13_4_61 := tailRank_109_51
private theorem hpT_g13_4_61 : buildWUTables 109 51 = (pB_g13_4_61, pT_g13_4_61) := rank_eq_109_51
private def pTbl_g13_4 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g13_4_5, pT_g13_4_5)
  | 14 => (pB_g13_4_14, pT_g13_4_14)
  | 36 => (pB_g13_4_36, pT_g13_4_36)
  | 42 => (pB_g13_4_42, pT_g13_4_42)
  | 49 => (pB_g13_4_49, pT_g13_4_49)
  | 51 => (pB_g13_4_51, pT_g13_4_51)
  | 55 => (pB_g13_4_55, pT_g13_4_55)
  | 61 => (pB_g13_4_61, pT_g13_4_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_4_9_14 : statsWU 265 66 32 = (269115, 39986870, 11569833, 7184866150) := groupStats_265_66_32
private def ivs_g13_4_9 : List AQInterval := [⟨14, 219, 2, 1145336, 4168196, 70320366061, 69431418770, 0⟩, ⟨14, 201, 1, 4168197, 6950000, 0, 0, 0⟩]
private def mask_g13_4_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269115, 39986870, 11569833, 7184866150)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_9 : checkProfileCanon true 9 13 4 ivs_g13_4_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_9) (mask := mask_g13_4_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_10_14 : statsWU 264 66 32 = (267960, 39680795, 11519222, 7103756275) := groupStats_264_66_32
private def ivs_g13_4_10 : List AQInterval := [⟨14, 221, 2, 1276407, 4430088, 57719657180, 56904860378, 0⟩, ⟨14, 202, 1, 4430089, 6950000, 0, 0, 0⟩]
private def mask_g13_4_10 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267960, 39680795, 11519222, 7103756275)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_10 : checkProfileCanon true 10 13 4 ivs_g13_4_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_10) (mask := mask_g13_4_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_10_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_11_14 : statsWU 263 66 32 = (266805, 39375875, 11468611, 7023257395) := groupStats_263_66_32
private def ivs_g13_4_11 : List AQInterval := [⟨14, 223, 2, 1407478, 4639404, 47588973256, 47021552515, 0⟩, ⟨14, 203, 1, 4639405, 6950000, 0, 0, 0⟩]
private def mask_g13_4_11 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266805, 39375875, 11468611, 7023257395)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_11 : checkProfileCanon true 11 13 4 ivs_g13_4_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_11) (mask := mask_g13_4_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_11_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_12_14 : statsWU 262 66 32 = (265650, 39072110, 11418000, 6943367200) := groupStats_262_66_32
private def ivs_g13_4_12 : List AQInterval := [⟨14, 225, 2, 1538549, 4814293, 39159250025, 38641163988, 0⟩, ⟨14, 204, 1, 4814294, 6950000, 0, 0, 0⟩]
private def mask_g13_4_12 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265650, 39072110, 11418000, 6943367200)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_12 : checkProfileCanon true 12 13 4 ivs_g13_4_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_12) (mask := mask_g13_4_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_12_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_13_14 : statsWU 261 66 32 = (264495, 38769500, 11367389, 6864083380) := groupStats_261_66_32
private def ivs_g13_4_13 : List AQInterval := [⟨14, 227, 2, 1669620, 4971803, 31597182887, 31055936066, 0⟩, ⟨14, 205, 1, 4971804, 6950000, 0, 0, 0⟩]
private def mask_g13_4_13 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264495, 38769500, 11367389, 6864083380)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_13 : checkProfileCanon true 13 13 4 ivs_g13_4_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_13) (mask := mask_g13_4_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_13_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_14_14 : statsWU 260 66 32 = (263340, 38468045, 11316778, 6785403625) := groupStats_260_66_32
private def ivs_g13_4_14 : List AQInterval := [⟨14, 229, 2, 1800691, 5109314, 24993503928, 24496237222, 0⟩, ⟨14, 206, 1, 5109315, 6950000, 0, 0, 0⟩]
private def mask_g13_4_14 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263340, 38468045, 11316778, 6785403625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_14 : checkProfileCanon true 14 13 4 ivs_g13_4_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_14) (mask := mask_g13_4_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_14_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_15_14 : statsWU 259 66 32 = (262185, 38167745, 11266167, 6707325625) := groupStats_259_66_32
private def ivs_g13_4_15 : List AQInterval := [⟨14, 230, 2, 1931762, 5236682, 15426943474, 14977574607, 0⟩, ⟨14, 207, 1, 5236683, 6950000, 0, 0, 0⟩]
private def mask_g13_4_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262185, 38167745, 11266167, 6707325625)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_15 : checkProfileCanon true 15 13 4 ivs_g13_4_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_15) (mask := mask_g13_4_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_16_14 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) := groupStats_258_66_32
private def ivs_g13_4_16 : List AQInterval := [⟨14, 232, 2, 2062833, 5352030, 9881262676, 9472563010, 0⟩, ⟨14, 207, 1, 5352031, 6950000, 0, 0, 0⟩]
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
private def ivs_g13_4_17 : List AQInterval := [⟨14, 234, 2, 2193904, 5457145, 4701480065, 4328114200, 0⟩, ⟨14, 208, 1, 5457146, 6950000, 0, 0, 0⟩]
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
private def ivs_g13_4_18 : List AQInterval := [⟨14, 236, 2, 2324975, 5540812, 0, 0, 0⟩, ⟨14, 208, 1, 5540813, 6950000, 0, 0, 0⟩]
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

private theorem hst_g13_4_19_14 : statsWU 255 66 32 = (257565, 36978095, 11063723, 6400984975) := groupStats_255_66_32
private def ivs_g13_4_19 : List AQInterval := [⟨14, 239, 2, 2456046, 5548053, 1045264854, 676918636, 0⟩, ⟨14, 208, 1, 5548054, 6950000, 0, 0, 0⟩]
private def mask_g13_4_19 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257565, 36978095, 11063723, 6400984975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_19 : checkProfileCanon true 19 13 4 ivs_g13_4_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_19) (mask := mask_g13_4_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_19_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_20_14 : statsWU 254 66 32 = (256410, 36683570, 11013112, 6325881100) := groupStats_254_66_32
private def ivs_g13_4_20 : List AQInterval := [⟨14, 241, 2, 2587117, 5469581, 0, 0, 0⟩, ⟨14, 208, 1, 5469582, 6950000, 0, 0, 0⟩]
private def mask_g13_4_20 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256410, 36683570, 11013112, 6325881100)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_20 : checkProfileCanon true 20 13 4 ivs_g13_4_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_20) (mask := mask_g13_4_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_20_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_21_14 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) := groupStats_253_66_32
private def ivs_g13_4_21 : List AQInterval := [⟨14, 239, 2, 2718188, 5166525, 0, 0, 0⟩, ⟨14, 206, 1, 5166526, 6950000, 0, 0, 0⟩]
private def mask_g13_4_21 (i : Nat) : Bool := (i == 14)
private def pSt_g13_4_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255255, 36390200, 10962501, 6251365120)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_21 : checkProfileCanon true 21 13 4 ivs_g13_4_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_21) (mask := mask_g13_4_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_14.symm)
    (by intro i hi; unfold mask_g13_4_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_21_14.symm)
    (by decide +kernel)

private theorem hst_g13_4_22_5 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_39
private def ivs_g13_4_22 : List AQInterval := [⟨5, 246, 2, 2849259, 4969112, 39821453362, 39112838688, 0⟩, ⟨5, 213, 1, 4969113, 6950000, 128214860720, 128026767225, 0⟩]
private def mask_g13_4_22 (i : Nat) : Bool := (i == 5)
private def pSt_g13_4_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_22 : checkProfileCanon true 22 13 4 ivs_g13_4_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_22) (mask := mask_g13_4_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_5.symm)
    (by intro i hi; unfold mask_g13_4_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_22_5.symm)
    (by decide +kernel)

private theorem hst_g13_4_23_5 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_39
private def ivs_g13_4_23 : List AQInterval := [⟨5, 248, 2, 2980330, 5140511, 29207584821, 28589745307, 0⟩, ⟨5, 214, 1, 5140512, 6950000, 111030266363, 110850015551, 0⟩]
private def mask_g13_4_23 (i : Nat) : Bool := (i == 5)
private def pSt_g13_4_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_23 : checkProfileCanon true 23 13 4 ivs_g13_4_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_23) (mask := mask_g13_4_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_5.symm)
    (by intro i hi; unfold mask_g13_4_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_23_5.symm)
    (by decide +kernel)

private theorem hst_g13_4_24_5 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_39
private def ivs_g13_4_24 : List AQInterval := [⟨5, 250, 2, 3111401, 5291365, 19850892496, 19306147828, 0⟩, ⟨5, 215, 1, 5291366, 6950000, 98554080883, 98374074420, 0⟩]
private def mask_g13_4_24 (i : Nat) : Bool := (i == 5)
private def pSt_g13_4_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_24 : checkProfileCanon true 24 13 4 ivs_g13_4_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_24) (mask := mask_g13_4_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_5.symm)
    (by intro i hi; unfold mask_g13_4_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_24_5.symm)
    (by decide +kernel)

private theorem hst_g13_4_25_5 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_39
private def ivs_g13_4_25 : List AQInterval := [⟨5, 252, 2, 3242472, 5425022, 11417706640, 10911408025, 0⟩, ⟨5, 216, 1, 5425023, 6950000, 89394965919, 89217593761, 0⟩]
private def mask_g13_4_25 (i : Nat) : Bool := (i == 5)
private def pSt_g13_4_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_25 : checkProfileCanon true 25 13 4 ivs_g13_4_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_25) (mask := mask_g13_4_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_5.symm)
    (by intro i hi; unfold mask_g13_4_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_25_5.symm)
    (by decide +kernel)

private theorem hst_g13_4_26_5 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_39
private def ivs_g13_4_26 : List AQInterval := [⟨5, 253, 2, 3373543, 5535399, 0, 0, 0⟩, ⟨5, 216, 1, 5535400, 6950000, 89732851075, 89553366787, 0⟩]
private def mask_g13_4_26 (i : Nat) : Bool := (i == 5)
private def pSt_g13_4_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_26 : checkProfileCanon true 26 13 4 ivs_g13_4_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_26) (mask := mask_g13_4_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_5.symm)
    (by intro i hi; unfold mask_g13_4_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_26_5.symm)
    (by decide +kernel)

private theorem hst_g13_4_27_51 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) := groupStats_273_80_39
private def ivs_g13_4_27 : List AQInterval := [⟨51, 262, 2, 3504614, 5315780, 60705210441, 59628026905, 0⟩, ⟨51, 281, 2, 5315781, 6950000, 0, 0, 0⟩]
private def mask_g13_4_27 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393120, 61287940, 20425520, 11403575260)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_27 : checkProfileCanon true 27 13 4 ivs_g13_4_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_27) (mask := mask_g13_4_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_27_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_28_51 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) := groupStats_272_80_39
private def ivs_g13_4_28 : List AQInterval := [⟨51, 265, 2, 3635685, 5562922, 48362179384, 47467248835, 0⟩, ⟨51, 283, 2, 5562923, 6950000, 0, 0, 0⟩]
private def mask_g13_4_28 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391440, 60829300, 20336220, 11278366540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_28 : checkProfileCanon true 28 13 4 ivs_g13_4_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_28) (mask := mask_g13_4_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_29_51 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) := groupStats_271_80_39
private def ivs_g13_4_29 : List AQInterval := [⟨51, 267, 2, 3766756, 5757156, 34706215158, 33947240045, 0⟩, ⟨51, 285, 2, 5757157, 6950000, 0, 0, 0⟩]
private def mask_g13_4_29 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389760, 60372340, 20246920, 11154073420)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_29 : checkProfileCanon true 29 13 4 ivs_g13_4_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_29) (mask := mask_g13_4_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_30_51 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) := groupStats_270_80_39
private def ivs_g13_4_30 : List AQInterval := [⟨51, 269, 2, 3897827, 5924131, 23029185415, 22374628221, 0⟩, ⟨51, 232, 1, 5924132, 6950000, 175573427007, 175148330208, 0⟩]
private def mask_g13_4_30 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388080, 59917060, 20157620, 11030692540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_30 : checkProfileCanon true 30 13 4 ivs_g13_4_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_30) (mask := mask_g13_4_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_31_51 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) := groupStats_269_80_39
private def ivs_g13_4_31 : List AQInterval := [⟨51, 271, 2, 4028898, 6069112, 12942811679, 12300153177, 0⟩, ⟨51, 232, 1, 6069113, 6950000, 170321467773, 169750503147, 0⟩]
private def mask_g13_4_31 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386400, 59463460, 20068320, 10908220540)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_31 : checkProfileCanon true 31 13 4 ivs_g13_4_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_31) (mask := mask_g13_4_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_32_51 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) := groupStats_268_80_39
private def ivs_g13_4_32 : List AQInterval := [⟨51, 273, 2, 4159969, 6195777, 4002343380, 3433638033, 0⟩, ⟨51, 233, 1, 6195778, 6950000, 147344256721, 147006737417, 0⟩]
private def mask_g13_4_32 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384720, 59011540, 19979020, 10786654060)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_32 : checkProfileCanon true 32 13 4 ivs_g13_4_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_32) (mask := mask_g13_4_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_32_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_33_51 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) := groupStats_267_80_39
private def ivs_g13_4_33 : List AQInterval := [⟨51, 275, 2, 4291040, 6239742, 0, 0, 0⟩, ⟨51, 234, 1, 6239743, 6950000, 156766380112, 156323402886, 0⟩]
private def mask_g13_4_33 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383040, 58561300, 19889720, 10665989740)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_33 : checkProfileCanon true 33 13 4 ivs_g13_4_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_33) (mask := mask_g13_4_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_33_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_34_51 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) := groupStats_266_80_39
private def ivs_g13_4_34 : List AQInterval := [⟨51, 278, 2, 4422111, 6206012, 0, 0, 0⟩, ⟨51, 238, 1, 6206013, 6950000, 179145399116, 178366489749, 0⟩]
private def mask_g13_4_34 (i : Nat) : Bool := (i == 51)
private def pSt_g13_4_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381360, 58112740, 19800420, 10546224220)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_34 : checkProfileCanon true 34 13 4 ivs_g13_4_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_34) (mask := mask_g13_4_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_51.symm)
    (by intro i hi; unfold mask_g13_4_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_34_51.symm)
    (by decide +kernel)

private theorem hst_g13_4_35_36 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_43
private def ivs_g13_4_35 : List AQInterval := [⟨36, 279, 2, 4553182, 6565077, 17626374462, 16897168283, 0⟩, ⟨36, 283, 2, 6565078, 6950000, 0, 0, 0⟩]
private def mask_g13_4_35 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_35 : checkProfileCanon true 35 13 4 ivs_g13_4_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_35) (mask := mask_g13_4_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_36_36 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private def ivs_g13_4_36 : List AQInterval := [⟨36, 281, 2, 4684253, 6729531, 4154231002, 3378742724, 0⟩, ⟨36, 285, 2, 6729532, 6950000, 0, 0, 0⟩]
private def mask_g13_4_36 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_36 : checkProfileCanon true 36 13 4 ivs_g13_4_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_36) (mask := mask_g13_4_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_37_36 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_43
private def ivs_g13_4_37 : List AQInterval := [⟨36, 284, 2, 4815324, 6851794, 0, 0, 0⟩, ⟨36, 286, 2, 6851795, 6950000, 0, 0, 0⟩]
private def mask_g13_4_37 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_37 : checkProfileCanon true 37 13 4 ivs_g13_4_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_37) (mask := mask_g13_4_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_38_36 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_43
private def ivs_g13_4_38 : List AQInterval := [⟨36, 287, 2, 4946395, 6900387, 0, 0, 0⟩, ⟨36, 289, 2, 6900388, 6950000, 0, 0, 0⟩]
private def mask_g13_4_38 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_38 : checkProfileCanon true 38 13 4 ivs_g13_4_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_38) (mask := mask_g13_4_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_39_36 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_43
private def ivs_g13_4_39 : List AQInterval := [⟨36, 289, 2, 5077466, 6802292, 0, 0, 0⟩, ⟨36, 242, 1, 6802293, 6950000, 179673037368, 179004466257, 0⟩]
private def mask_g13_4_39 (i : Nat) : Bool := (i == 36)
private def pSt_g13_4_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_39 : checkProfileCanon true 39 13 4 ivs_g13_4_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_39) (mask := mask_g13_4_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_36.symm)
    (by intro i hi; unfold mask_g13_4_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_4_40_36 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_43
private theorem hst_g13_4_40_55 : statsWU 170 58 27 = (127232, 12592160, 4753644, 1469567008) := groupStats_170_58_27
private def ivs_g13_4_40 : List AQInterval := [⟨36, 284, 2, 5208537, 6278633, 0, 0, 0⟩, ⟨55, 177, 1, 6278634, 6950000, 0, 0, 0⟩]
private def mask_g13_4_40 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_4_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440550, 67628220, 24825240, 12271406070)
  | 55 => (127232, 12592160, 4753644, 1469567008)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_40 : checkProfileCanon true 40 13 4 ivs_g13_4_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_40) (mask := mask_g13_4_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_40_36.symm | inr hi => subst hi; exact hst_g13_4_40_55.symm)
    (by decide +kernel)

private theorem hst_g13_4_41_36 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_43
private theorem hst_g13_4_41_55 : statsWU 169 58 27 = (126336, 12439840, 4719218, 1443672608) := groupStats_169_58_27
private def ivs_g13_4_41 : List AQInterval := [⟨36, 286, 2, 5339608, 5829783, 0, 0, 0⟩, ⟨55, 179, 1, 5829784, 6950000, 8873451159, 8749426431, 0⟩]
private def mask_g13_4_41 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_4_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (438570, 67103520, 24710730, 12132360570)
  | 55 => (126336, 12439840, 4719218, 1443672608)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_41 : checkProfileCanon true 41 13 4 ivs_g13_4_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_41) (mask := mask_g13_4_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_4_36.symm | inr hi => subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_4_41_36.symm | inr hi => subst hi; exact hst_g13_4_41_55.symm)
    (by decide +kernel)

private theorem hst_g13_4_42_42 : statsWU 313 90 43 = (568128, 101321968, 33217514, 21596009072) := groupStats_313_90_43
private def ivs_g13_4_42 : List AQInterval := [⟨42, 317, 2, 5470679, 6950000, 49913413579, 47350002286, 0⟩]
private def mask_g13_4_42 (i : Nat) : Bool := (i == 42)
private def pSt_g13_4_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (568128, 101321968, 33217514, 21596009072)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_42 : checkProfileCanon true 42 13 4 ivs_g13_4_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_42) (mask := mask_g13_4_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_42.symm)
    (by intro i hi; unfold mask_g13_4_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_42_42.symm)
    (by decide +kernel)

private theorem hst_g13_4_43_49 : statsWU 277 105 50 = (644028, 105421148, 43563690, 20138622280) := groupStats_277_105_50
private def ivs_g13_4_43 : List AQInterval := [⟨49, 294, 2, 5601750, 6950000, 56178115772, 54573491562, 0⟩]
private def mask_g13_4_43 (i : Nat) : Bool := (i == 49)
private def pSt_g13_4_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (644028, 105421148, 43563690, 20138622280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_43 : checkProfileCanon true 43 13 4 ivs_g13_4_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_43) (mask := mask_g13_4_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_49.symm)
    (by intro i hi; unfold mask_g13_4_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_43_49.symm)
    (by decide +kernel)

private theorem hst_g13_4_44_49 : statsWU 276 105 50 = (641172, 104630036, 43364450, 19919484256) := groupStats_276_105_50
private def ivs_g13_4_44 : List AQInterval := [⟨49, 293, 2, 5732821, 6950000, 33451294730, 32395161711, 0⟩]
private def mask_g13_4_44 (i : Nat) : Bool := (i == 49)
private def pSt_g13_4_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (641172, 104630036, 43364450, 19919484256)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_44 : checkProfileCanon true 44 13 4 ivs_g13_4_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_44) (mask := mask_g13_4_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_49.symm)
    (by intro i hi; unfold mask_g13_4_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_44_49.symm)
    (by decide +kernel)

private theorem hst_g13_4_45_61 : statsWU 291 109 51 = (728650, 125083894, 51147538, 25084394452) := groupStats_291_109_51
private def ivs_g13_4_45 : List AQInterval := [⟨61, 306, 2, 5863892, 6950000, 86088137208, 81608218910, 0⟩]
private def mask_g13_4_45 (i : Nat) : Bool := (i == 61)
private def pSt_g13_4_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (728650, 125083894, 51147538, 25084394452)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_45 : checkProfileCanon true 45 13 4 ivs_g13_4_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_45) (mask := mask_g13_4_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_61.symm)
    (by intro i hi; unfold mask_g13_4_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_45_61.symm)
    (by decide +kernel)

private theorem hst_g13_4_46_61 : statsWU 290 109 51 = (725582, 124191106, 50925524, 24824593144) := groupStats_290_109_51
private def ivs_g13_4_46 : List AQInterval := [⟨61, 305, 2, 5994963, 6950000, 66823105667, 64930383571, 0⟩]
private def mask_g13_4_46 (i : Nat) : Bool := (i == 61)
private def pSt_g13_4_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (725582, 124191106, 50925524, 24824593144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_46 : checkProfileCanon true 46 13 4 ivs_g13_4_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_46) (mask := mask_g13_4_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_61.symm)
    (by intro i hi; unfold mask_g13_4_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_46_61.symm)
    (by decide +kernel)

private theorem hst_g13_4_47_61 : statsWU 289 109 51 = (722514, 123301386, 50703510, 24566574344) := groupStats_289_109_51
private def ivs_g13_4_47 : List AQInterval := [⟨61, 305, 2, 6126034, 6950000, 35160342931, 34048678470, 0⟩]
private def mask_g13_4_47 (i : Nat) : Bool := (i == 61)
private def pSt_g13_4_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (722514, 123301386, 50703510, 24566574344)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_47 : checkProfileCanon true 47 13 4 ivs_g13_4_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_47) (mask := mask_g13_4_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_61.symm)
    (by intro i hi; unfold mask_g13_4_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_47_61.symm)
    (by decide +kernel)

private theorem hst_g13_4_48_61 : statsWU 288 109 51 = (719446, 122414734, 50481496, 24310331916) := groupStats_288_109_51
private def ivs_g13_4_48 : List AQInterval := [⟨61, 305, 2, 6257105, 6950000, 17121958944, 16399004234, 0⟩]
private def mask_g13_4_48 (i : Nat) : Bool := (i == 61)
private def pSt_g13_4_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (719446, 122414734, 50481496, 24310331916)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_48 : checkProfileCanon true 48 13 4 ivs_g13_4_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_48) (mask := mask_g13_4_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_61.symm)
    (by intro i hi; unfold mask_g13_4_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_48_61.symm)
    (by decide +kernel)

private theorem hst_g13_4_49_55 : statsWU 161 58 27 = (119168, 11253536, 4443810, 1247301664) := groupStats_161_58_27
private def ivs_g13_4_49 : List AQInterval := [⟨55, 188, 1, 6388176, 6950000, 5995131031, 5799832870, 0⟩]
private def mask_g13_4_49 (i : Nat) : Bool := (i == 55)
private def pSt_g13_4_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (119168, 11253536, 4443810, 1247301664)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_49 : checkProfileCanon true 49 13 4 ivs_g13_4_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_49) (mask := mask_g13_4_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_49_55.symm)
    (by decide +kernel)

private theorem hst_g13_4_50_55 : statsWU 160 58 27 = (118272, 11109280, 4409384, 1224076448) := groupStats_160_58_27
private def ivs_g13_4_50 : List AQInterval := [⟨55, 188, 1, 6519247, 6950000, 0, 0, 0⟩]
private def mask_g13_4_50 (i : Nat) : Bool := (i == 55)
private def pSt_g13_4_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (118272, 11109280, 4409384, 1224076448)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_4_50 : checkProfileCanon true 50 13 4 ivs_g13_4_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_4) (ySt := yStLit) (pSt := pSt_g13_4_50) (mask := mask_g13_4_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_4_55.symm)
    (by intro i hi; unfold mask_g13_4_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_4_50_55.symm)
    (by decide +kernel)

theorem groupHi_13_4_ok (d : Nat) (hd1 : 9 ≤ d) (hd2 : d ≤ 50) :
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
  | 47 => exact ⟨ivs_g13_4_47, hpr_g13_4_47⟩
  | 48 => exact ⟨ivs_g13_4_48, hpr_g13_4_48⟩
  | 49 => exact ⟨ivs_g13_4_49, hpr_g13_4_49⟩
  | 50 => exact ⟨ivs_g13_4_50, hpr_g13_4_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
