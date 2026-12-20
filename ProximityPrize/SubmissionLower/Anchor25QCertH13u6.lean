import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup42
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

private abbrev pB_g13_6_5 := baseRank_75_37
private abbrev pT_g13_6_5 := tailRank_75_37
private theorem hpT_g13_6_5 : buildWUTables 75 37 = (pB_g13_6_5, pT_g13_6_5) := rank_eq_75_37
private abbrev pB_g13_6_14 := baseRank_66_30
private abbrev pT_g13_6_14 := tailRank_66_30
private theorem hpT_g13_6_14 : buildWUTables 66 30 = (pB_g13_6_14, pT_g13_6_14) := rank_eq_66_30
private abbrev pB_g13_6_36 := baseRank_87_41
private abbrev pT_g13_6_36 := tailRank_87_41
private theorem hpT_g13_6_36 : buildWUTables 87 41 = (pB_g13_6_36, pT_g13_6_36) := rank_eq_87_41
private abbrev pB_g13_6_42 := baseRank_90_41
private abbrev pT_g13_6_42 := tailRank_90_41
private theorem hpT_g13_6_42 : buildWUTables 90 41 = (pB_g13_6_42, pT_g13_6_42) := rank_eq_90_41
private abbrev pB_g13_6_49 := baseRank_105_48
private abbrev pT_g13_6_49 := tailRank_105_48
private theorem hpT_g13_6_49 : buildWUTables 105 48 = (pB_g13_6_49, pT_g13_6_49) := rank_eq_105_48
private abbrev pB_g13_6_51 := baseRank_80_37
private abbrev pT_g13_6_51 := tailRank_80_37
private theorem hpT_g13_6_51 : buildWUTables 80 37 = (pB_g13_6_51, pT_g13_6_51) := rank_eq_80_37
private abbrev pB_g13_6_55 := baseRank_58_25
private abbrev pT_g13_6_55 := tailRank_58_25
private theorem hpT_g13_6_55 : buildWUTables 58 25 = (pB_g13_6_55, pT_g13_6_55) := rank_eq_58_25
private abbrev pB_g13_6_61 := baseRank_109_49
private abbrev pT_g13_6_61 := tailRank_109_49
private theorem hpT_g13_6_61 : buildWUTables 109 49 = (pB_g13_6_61, pT_g13_6_61) := rank_eq_109_49
private def pTbl_g13_6 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g13_6_5, pT_g13_6_5)
  | 14 => (pB_g13_6_14, pT_g13_6_14)
  | 36 => (pB_g13_6_36, pT_g13_6_36)
  | 42 => (pB_g13_6_42, pT_g13_6_42)
  | 49 => (pB_g13_6_49, pT_g13_6_49)
  | 51 => (pB_g13_6_51, pT_g13_6_51)
  | 55 => (pB_g13_6_55, pT_g13_6_55)
  | 61 => (pB_g13_6_61, pT_g13_6_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_6_7_14 : statsWU 267 66 30 = (269545, 40320491, 11550042, 7297976755) := groupStats_267_66_30
private def ivs_g13_6_7 : List AQInterval := [⟨14, 216, 2, 883194, 3963141, 70580229234, 69804454940, 0⟩, ⟨14, 200, 1, 3963142, 6950000, 0, 0, 0⟩]
private def mask_g13_6_7 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_7 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (269545, 40320491, 11550042, 7297976755)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_7 : checkProfileCanon true 7 13 6 ivs_g13_6_7 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_7) (mask := mask_g13_6_7) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_7 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_7_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_8_14 : statsWU 266 66 30 = (268398, 40014242, 11499946, 7216208272) := groupStats_266_66_30
private def ivs_g13_6_8 : List AQInterval := [⟨14, 219, 2, 1014265, 4214573, 61940815055, 61210258701, 0⟩, ⟨14, 201, 1, 4214574, 6950000, 0, 0, 0⟩]
private def mask_g13_6_8 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_8 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (268398, 40014242, 11499946, 7216208272)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_8 : checkProfileCanon true 8 13 6 ivs_g13_6_8 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_8) (mask := mask_g13_6_8) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_8 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_8_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_9_14 : statsWU 265 66 30 = (267251, 39709140, 11449850, 7135051140) := groupStats_265_66_30
private def ivs_g13_6_9 : List AQInterval := [⟨14, 221, 2, 1145336, 4421440, 52028526181, 51378220604, 0⟩, ⟨14, 202, 1, 4421441, 6950000, 0, 0, 0⟩]
private def mask_g13_6_9 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_9 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267251, 39709140, 11449850, 7135051140)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_9 : checkProfileCanon true 9 13 6 ivs_g13_6_9 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_9) (mask := mask_g13_6_9) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_9 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_9_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_10_14 : statsWU 264 66 30 = (266104, 39405185, 11399754, 7054503065) := groupStats_264_66_30
private def ivs_g13_6_10 : List AQInterval := [⟨14, 223, 2, 1276407, 4600713, 43440251100, 42855842695, 0⟩, ⟨14, 203, 1, 4600714, 6950000, 0, 0, 0⟩]
private def mask_g13_6_10 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (266104, 39405185, 11399754, 7054503065)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_10 : checkProfileCanon true 10 13 6 ivs_g13_6_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_10) (mask := mask_g13_6_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_10_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_11_14 : statsWU 263 66 30 = (264957, 39102377, 11349658, 6974561753) := groupStats_263_66_30
private def ivs_g13_6_11 : List AQInterval := [⟨14, 225, 2, 1407478, 4759827, 35836949438, 35307760132, 0⟩, ⟨14, 204, 1, 4759828, 6950000, 0, 0, 0⟩]
private def mask_g13_6_11 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264957, 39102377, 11349658, 6974561753)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_11 : checkProfileCanon true 11 13 6 ivs_g13_6_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_11) (mask := mask_g13_6_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_11_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_12_14 : statsWU 262 66 30 = (263810, 38800716, 11299562, 6895224910) := groupStats_262_66_30
private def ivs_g13_6_12 : List AQInterval := [⟨14, 226, 2, 1538549, 4903880, 25509081464, 25027414351, 0⟩, ⟨14, 205, 1, 4903881, 6950000, 0, 0, 0⟩]
private def mask_g13_6_12 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263810, 38800716, 11299562, 6895224910)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_12 : checkProfileCanon true 12 13 6 ivs_g13_6_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_12) (mask := mask_g13_6_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_12_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_13_14 : statsWU 261 66 30 = (262663, 38500202, 11249466, 6816490242) := groupStats_261_66_30
private def ivs_g13_6_13 : List AQInterval := [⟨14, 228, 2, 1669620, 5036272, 19212842217, 18771685714, 0⟩, ⟨14, 206, 1, 5036273, 6950000, 0, 0, 0⟩]
private def mask_g13_6_13 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262663, 38500202, 11249466, 6816490242)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_13 : checkProfileCanon true 13 13 6 ivs_g13_6_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_13) (mask := mask_g13_6_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_13_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_14_14 : statsWU 260 66 30 = (261516, 38200835, 11199370, 6738355455) := groupStats_260_66_30
private def ivs_g13_6_14 : List AQInterval := [⟨14, 230, 2, 1800691, 5157754, 13385661379, 12979964615, 0⟩, ⟨14, 206, 1, 5157755, 6950000, 0, 0, 0⟩]
private def mask_g13_6_14 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (261516, 38200835, 11199370, 6738355455)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_14 : checkProfileCanon true 14 13 6 ivs_g13_6_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_14) (mask := mask_g13_6_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_14_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_15_14 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) := groupStats_259_66_30
private def ivs_g13_6_15 : List AQInterval := [⟨14, 231, 2, 1931762, 5267379, 4765965188, 4391838994, 0⟩, ⟨14, 207, 1, 5267380, 6950000, 0, 0, 0⟩]
private def mask_g13_6_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (260369, 37902615, 11149274, 6660818255)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_15 : checkProfileCanon true 15 13 6 ivs_g13_6_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_15) (mask := mask_g13_6_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_16_14 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) := groupStats_258_66_30
private def ivs_g13_6_16 : List AQInterval := [⟨14, 233, 2, 2062833, 5358138, 0, 0, 0⟩, ⟨14, 207, 1, 5358139, 6950000, 0, 0, 0⟩]
private def mask_g13_6_16 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_16 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (259222, 37605542, 11099178, 6583876348)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_16 : checkProfileCanon true 16 13 6 ivs_g13_6_16 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_16) (mask := mask_g13_6_16) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_16 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_16_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_17_14 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) := groupStats_257_66_30
private def ivs_g13_6_17 : List AQInterval := [⟨14, 236, 2, 2193904, 5402536, 0, 0, 0⟩, ⟨14, 208, 1, 5402537, 6950000, 0, 0, 0⟩]
private def mask_g13_6_17 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_17 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (258075, 37309616, 11049082, 6507527440)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_17 : checkProfileCanon true 17 13 6 ivs_g13_6_17 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_17) (mask := mask_g13_6_17) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_17 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_17_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_18_14 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) := groupStats_256_66_30
private def ivs_g13_6_18 : List AQInterval := [⟨14, 238, 2, 2324975, 5350351, 0, 0, 0⟩, ⟨14, 207, 1, 5350352, 6950000, 0, 0, 0⟩]
private def mask_g13_6_18 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_18 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256928, 37014837, 10998986, 6431769237)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_18 : checkProfileCanon true 18 13 6 ivs_g13_6_18 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_18) (mask := mask_g13_6_18) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_18 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_18_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_19_14 : statsWU 255 66 30 = (255781, 36721205, 10948890, 6356599445) := groupStats_255_66_30
private def ivs_g13_6_19 : List AQInterval := [⟨14, 239, 2, 2456046, 5173363, 0, 0, 0⟩, ⟨14, 206, 1, 5173364, 6950000, 0, 0, 0⟩]
private def mask_g13_6_19 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255781, 36721205, 10948890, 6356599445)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_19 : checkProfileCanon true 19 13 6 ivs_g13_6_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_19) (mask := mask_g13_6_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_19_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_20_14 : statsWU 254 66 30 = (254634, 36428720, 10898794, 6282015770) := groupStats_254_66_30
private def ivs_g13_6_20 : List AQInterval := [⟨14, 235, 2, 2587117, 4746956, 0, 0, 0⟩, ⟨14, 204, 1, 4746957, 6950000, 1867612117, 1755480970, 0⟩]
private def mask_g13_6_20 (i : Nat) : Bool := (i == 14)
private def pSt_g13_6_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254634, 36428720, 10898794, 6282015770)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_20 : checkProfileCanon true 20 13 6 ivs_g13_6_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_20) (mask := mask_g13_6_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_14.symm)
    (by intro i hi; unfold mask_g13_6_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_20_14.symm)
    (by decide +kernel)

private theorem hst_g13_6_21_5 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) := groupStats_263_75_37
private def ivs_g13_6_21 : List AQInterval := [⟨5, 244, 2, 2718188, 4767246, 52265059447, 51440165452, 0⟩, ⟨5, 212, 1, 4767247, 6950000, 162408204559, 162153556421, 0⟩]
private def mask_g13_6_21 (i : Nat) : Bool := (i == 5)
private def pSt_g13_6_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (335673, 50251903, 16361774, 8999336567)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_21 : checkProfileCanon true 21 13 6 ivs_g13_6_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_21) (mask := mask_g13_6_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_5.symm)
    (by intro i hi; unfold mask_g13_6_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_21_5.symm)
    (by decide +kernel)

private theorem hst_g13_6_22_5 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) := groupStats_262_75_37
private def ivs_g13_6_22 : List AQInterval := [⟨5, 246, 2, 2849259, 4969112, 39821453362, 39112838688, 0⟩, ⟨5, 213, 1, 4969113, 6950000, 128214860720, 128026767225, 0⟩]
private def mask_g13_6_22 (i : Nat) : Bool := (i == 5)
private def pSt_g13_6_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (334191, 49862137, 16287921, 8896828109)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_22 : checkProfileCanon true 22 13 6 ivs_g13_6_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_22) (mask := mask_g13_6_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_5.symm)
    (by intro i hi; unfold mask_g13_6_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_22_5.symm)
    (by decide +kernel)

private theorem hst_g13_6_23_5 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_37
private def ivs_g13_6_23 : List AQInterval := [⟨5, 248, 2, 2980330, 5140511, 29207584821, 28589745307, 0⟩, ⟨5, 214, 1, 5140512, 6950000, 111030266363, 110850015551, 0⟩]
private def mask_g13_6_23 (i : Nat) : Bool := (i == 5)
private def pSt_g13_6_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_23 : checkProfileCanon true 23 13 6 ivs_g13_6_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_23) (mask := mask_g13_6_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_5.symm)
    (by intro i hi; unfold mask_g13_6_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_23_5.symm)
    (by decide +kernel)

private theorem hst_g13_6_24_5 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_37
private def ivs_g13_6_24 : List AQInterval := [⟨5, 250, 2, 3111401, 5291365, 19850892496, 19306147828, 0⟩, ⟨5, 215, 1, 5291366, 6950000, 98554080883, 98374074420, 0⟩]
private def mask_g13_6_24 (i : Nat) : Bool := (i == 5)
private def pSt_g13_6_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_24 : checkProfileCanon true 24 13 6 ivs_g13_6_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_24) (mask := mask_g13_6_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_5.symm)
    (by intro i hi; unfold mask_g13_6_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_24_5.symm)
    (by decide +kernel)

private theorem hst_g13_6_25_5 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_37
private def ivs_g13_6_25 : List AQInterval := [⟨5, 252, 2, 3242472, 5425022, 11417706640, 10911408025, 0⟩, ⟨5, 216, 1, 5425023, 6950000, 89394965919, 89217593761, 0⟩]
private def mask_g13_6_25 (i : Nat) : Bool := (i == 5)
private def pSt_g13_6_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_25 : checkProfileCanon true 25 13 6 ivs_g13_6_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_25) (mask := mask_g13_6_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_5.symm)
    (by intro i hi; unfold mask_g13_6_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_25_5.symm)
    (by decide +kernel)

private theorem hst_g13_6_26_51 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) := groupStats_274_80_37
private def ivs_g13_6_26 : List AQInterval := [⟨51, 261, 2, 3373543, 5229624, 58533610464, 57336876890, 0⟩, ⟨51, 282, 2, 5229625, 6922023, 0, 0, 0⟩, ⟨51, 283, 2, 6922024, 6950000, 0, 0, 0⟩]
private def mask_g13_6_26 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (392920, 61453106, 20367487, 11474711534)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_26 : checkProfileCanon true 26 13 6 ivs_g13_6_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_26) (mask := mask_g13_6_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_26_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_27_51 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) := groupStats_273_80_37
private def ivs_g13_6_27 : List AQInterval := [⟨51, 264, 2, 3504614, 5472240, 46628565257, 45672246150, 0⟩, ⟨51, 232, 1, 5472241, 6950000, 202885089745, 202337678784, 0⟩]
private def mask_g13_6_27 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391248, 60994978, 20278814, 11349184462)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_27 : checkProfileCanon true 27 13 6 ivs_g13_6_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_27) (mask := mask_g13_6_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_27_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_28_51 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) := groupStats_272_80_37
private def ivs_g13_6_28 : List AQInterval := [⟨51, 266, 2, 3635685, 5663718, 33216204607, 32324170580, 0⟩, ⟨51, 231, 1, 5663719, 6950000, 189155011446, 188653984566, 0⟩]
private def mask_g13_6_28 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389576, 60538522, 20190141, 11224571974)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_28 : checkProfileCanon true 28 13 6 ivs_g13_6_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_28) (mask := mask_g13_6_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_29_51 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) := groupStats_271_80_37
private def ivs_g13_6_29 : List AQInterval := [⟨51, 267, 2, 3766756, 5818195, 17189716647, 16434387790, 0⟩, ⟨51, 231, 1, 5818196, 6950000, 179340929754, 178885266068, 0⟩]
private def mask_g13_6_29 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (387904, 60083738, 20101468, 11100870726)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_29 : checkProfileCanon true 29 13 6 ivs_g13_6_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_29) (mask := mask_g13_6_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_30_51 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) := groupStats_270_80_37
private def ivs_g13_6_30 : List AQInterval := [⟨51, 269, 2, 3897827, 5954733, 7919990155, 7268578122, 0⟩, ⟨51, 232, 1, 5954734, 6950000, 154693746099, 154347841199, 0⟩]
private def mask_g13_6_30 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386232, 59630626, 20012795, 10978077374)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_30 : checkProfileCanon true 30 13 6 ivs_g13_6_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_30) (mask := mask_g13_6_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_31_51 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) := groupStats_269_80_37
private def ivs_g13_6_31 : List AQInterval := [⟨51, 272, 2, 4028898, 6071493, 4675639300, 4106826751, 0⟩, ⟨51, 232, 1, 6071494, 6950000, 158071363648, 157679112052, 0⟩]
private def mask_g13_6_31 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384560, 59179186, 19924122, 10856188574)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_31 : checkProfileCanon true 31 13 6 ivs_g13_6_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_31) (mask := mask_g13_6_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_32_51 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) := groupStats_268_80_37
private def ivs_g13_6_32 : List AQInterval := [⟨51, 274, 2, 4159969, 6122995, 0, 0, 0⟩, ⟨51, 233, 1, 6122996, 6950000, 169664748202, 168854863481, 0⟩]
private def mask_g13_6_32 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (382888, 58729418, 19835449, 10735200982)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_32 : checkProfileCanon true 32 13 6 ivs_g13_6_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_32) (mask := mask_g13_6_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_32_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_33_51 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) := groupStats_267_80_37
private def ivs_g13_6_33 : List AQInterval := [⟨51, 277, 2, 4291040, 6073428, 0, 0, 0⟩, ⟨51, 239, 1, 6073429, 6950000, 187717851623, 186764548199, 0⟩]
private def mask_g13_6_33 (i : Nat) : Bool := (i == 51)
private def pSt_g13_6_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381216, 58281322, 19746776, 10615111254)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_33 : checkProfileCanon true 33 13 6 ivs_g13_6_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_33) (mask := mask_g13_6_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_51.symm)
    (by intro i hi; unfold mask_g13_6_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_33_51.symm)
    (by decide +kernel)

private theorem hst_g13_6_34_36 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) := groupStats_271_87_41
private def ivs_g13_6_34 : List AQInterval := [⟨36, 278, 2, 4422111, 6414246, 26765987244, 26004058872, 0⟩, ⟨36, 284, 2, 6414247, 6950000, 0, 0, 0⟩]
private def mask_g13_6_34 (i : Nat) : Bool := (i == 36)
private def pSt_g13_6_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (451059, 70602413, 25394628, 13088030263)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_34 : checkProfileCanon true 34 13 6 ivs_g13_6_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_34) (mask := mask_g13_6_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_34_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_35_36 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) := groupStats_270_87_41
private def ivs_g13_6_35 : List AQInterval := [⟨36, 280, 2, 4553182, 6590430, 12265590060, 11597460339, 0⟩, ⟨36, 285, 2, 6590431, 6950000, 0, 0, 0⟩]
private def mask_g13_6_35 (i : Nat) : Bool := (i == 36)
private def pSt_g13_6_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (449085, 70067459, 25280633, 12943057729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_35 : checkProfileCanon true 35 13 6 ivs_g13_6_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_35) (mask := mask_g13_6_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_36_36 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) := groupStats_269_87_41
private def ivs_g13_6_36 : List AQInterval := [⟨36, 282, 2, 4684253, 6735283, 0, 0, 0⟩, ⟨36, 287, 2, 6735284, 6950000, 0, 0, 0⟩]
private def mask_g13_6_36 (i : Nat) : Bool := (i == 36)
private def pSt_g13_6_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (447111, 69534479, 25166638, 12799153129)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_36 : checkProfileCanon true 36 13 6 ivs_g13_6_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_36) (mask := mask_g13_6_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_37_36 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) := groupStats_268_87_41
private def ivs_g13_6_37 : List AQInterval := [⟨36, 286, 2, 4815324, 6802867, 4055602642, 3390601305, 0⟩, ⟨36, 289, 2, 6802868, 6950000, 0, 0, 0⟩]
private def mask_g13_6_37 (i : Nat) : Bool := (i == 36)
private def pSt_g13_6_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (445137, 69003473, 25052643, 12656312515)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_37 : checkProfileCanon true 37 13 6 ivs_g13_6_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_37) (mask := mask_g13_6_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_38_36 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) := groupStats_267_87_41
private def ivs_g13_6_38 : List AQInterval := [⟨36, 288, 2, 4946395, 6778495, 0, 0, 0⟩, ⟨36, 240, 1, 6778496, 6950000, 170696170853, 170134109223, 0⟩]
private def mask_g13_6_38 (i : Nat) : Bool := (i == 36)
private def pSt_g13_6_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (443163, 68474441, 24938648, 12514531939)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_38 : checkProfileCanon true 38 13 6 ivs_g13_6_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_38) (mask := mask_g13_6_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_39_5 : statsWU 245 75 37 = (308997, 43462861, 15032420, 7270807349) := groupStats_245_75_37
private theorem hst_g13_6_39_36 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) := groupStats_266_87_41
private def ivs_g13_6_39 : List AQInterval := [⟨36, 285, 2, 5077466, 6454525, 0, 0, 0⟩, ⟨5, 224, 1, 6454526, 6950000, 90751595337, 90427109568, 0⟩]
private def mask_g13_6_39 (i : Nat) : Bool := (i == 5) || ((i == 36))
private def pSt_g13_6_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (308997, 43462861, 15032420, 7270807349)
  | 36 => (441189, 67947383, 24824653, 12373807453)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_39 : checkProfileCanon true 39 13 6 ivs_g13_6_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_39) (mask := mask_g13_6_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_5.symm | inr hi => subst hi; exact hpT_g13_6_36.symm)
    (by intro i hi; unfold mask_g13_6_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_39_5.symm | inr hi => subst hi; exact hst_g13_6_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_6_40_36 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) := groupStats_265_87_41
private theorem hst_g13_6_40_55 : statsWU 170 58 25 = (125528, 12422631, 4659252, 1449834919) := groupStats_170_58_25
private def ivs_g13_6_40 : List AQInterval := [⟨36, 284, 2, 5208537, 5831821, 0, 0, 0⟩, ⟨55, 178, 1, 5831822, 6950000, 0, 0, 0⟩]
private def mask_g13_6_40 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_6_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (439215, 67422299, 24710658, 12234135109)
  | 55 => (125528, 12422631, 4659252, 1449834919)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_40 : checkProfileCanon true 40 13 6 ivs_g13_6_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_40) (mask := mask_g13_6_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_6_36.symm | inr hi => subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_6_40_36.symm | inr hi => subst hi; exact hst_g13_6_40_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_41_42 : statsWU 314 90 41 = (567000, 101403575, 33060580, 21680169175) := groupStats_314_90_41
private def ivs_g13_6_41 : List AQInterval := [⟨42, 314, 2, 5339608, 6950000, 36371305497, 35218032426, 0⟩]
private def mask_g13_6_41 (i : Nat) : Bool := (i == 42)
private def pSt_g13_6_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (567000, 101403575, 33060580, 21680169175)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_41 : checkProfileCanon true 41 13 6 ivs_g13_6_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_41) (mask := mask_g13_6_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_42.symm)
    (by intro i hi; unfold mask_g13_6_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_41_42.symm)
    (by decide +kernel)

private theorem hst_g13_6_42_49 : statsWU 278 105 48 = (643713, 105691138, 43439774, 20259199842) := groupStats_278_105_48
private def ivs_g13_6_42 : List AQInterval := [⟨49, 294, 2, 5470679, 6950000, 65097169284, 62362531865, 0⟩]
private def mask_g13_6_42 (i : Nat) : Bool := (i == 49)
private def pSt_g13_6_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (643713, 105691138, 43439774, 20259199842)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_42 : checkProfileCanon true 42 13 6 ivs_g13_6_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_42) (mask := mask_g13_6_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_49.symm)
    (by intro i hi; unfold mask_g13_6_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_42_49.symm)
    (by decide +kernel)

private theorem hst_g13_6_43_49 : statsWU 277 105 48 = (640871, 104901062, 43241961, 20039558714) := groupStats_277_105_48
private def ivs_g13_6_43 : List AQInterval := [⟨49, 293, 2, 5601750, 6950000, 32242684474, 30677496669, 0⟩]
private def mask_g13_6_43 (i : Nat) : Bool := (i == 49)
private def pSt_g13_6_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (640871, 104901062, 43241961, 20039558714)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_43 : checkProfileCanon true 43 13 6 ivs_g13_6_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_43) (mask := mask_g13_6_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_49.symm)
    (by intro i hi; unfold mask_g13_6_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_43_49.symm)
    (by decide +kernel)

private theorem hst_g13_6_44_61 : statsWU 292 109 49 = (727425, 125236050, 50919150, 25196785050) := groupStats_292_109_49
private def ivs_g13_6_44 : List AQInterval := [⟨61, 306, 2, 5732821, 6950000, 78610330818, 76710790050, 0⟩]
private def mask_g13_6_44 (i : Nat) : Bool := (i == 61)
private def pSt_g13_6_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (727425, 125236050, 50919150, 25196785050)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_44 : checkProfileCanon true 44 13 6 ivs_g13_6_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_44) (mask := mask_g13_6_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_61.symm)
    (by intro i hi; unfold mask_g13_6_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_44_61.symm)
    (by decide +kernel)

private theorem hst_g13_6_45_61 : statsWU 291 109 49 = (724375, 124345450, 50699025, 24936729850) := groupStats_291_109_49
private def ivs_g13_6_45 : List AQInterval := [⟨61, 305, 2, 5863892, 6950000, 48718497569, 47330849390, 0⟩]
private def mask_g13_6_45 (i : Nat) : Bool := (i == 61)
private def pSt_g13_6_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (724375, 124345450, 50699025, 24936729850)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_45 : checkProfileCanon true 45 13 6 ivs_g13_6_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_45) (mask := mask_g13_6_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_61.symm)
    (by intro i hi; unfold mask_g13_6_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_45_61.symm)
    (by decide +kernel)

private theorem hst_g13_6_46_61 : statsWU 290 109 49 = (721325, 123457900, 50478900, 24678452800) := groupStats_290_109_49
private def ivs_g13_6_46 : List AQInterval := [⟨61, 304, 2, 5994963, 6950000, 50524010296, 49292837530, 0⟩]
private def mask_g13_6_46 (i : Nat) : Bool := (i == 61)
private def pSt_g13_6_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (721325, 123457900, 50478900, 24678452800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_46 : checkProfileCanon true 46 13 6 ivs_g13_6_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_46) (mask := mask_g13_6_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_61.symm)
    (by intro i hi; unfold mask_g13_6_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_46_61.symm)
    (by decide +kernel)

private theorem hst_g13_6_47_61 : statsWU 289 109 49 = (718275, 122573400, 50258775, 24421947800) := groupStats_289_109_49
private def ivs_g13_6_47 : List AQInterval := [⟨61, 305, 2, 6126034, 6950000, 0, 0, 0⟩]
private def mask_g13_6_47 (i : Nat) : Bool := (i == 61)
private def pSt_g13_6_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (718275, 122573400, 50258775, 24421947800)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_47 : checkProfileCanon true 47 13 6 ivs_g13_6_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_47) (mask := mask_g13_6_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_61.symm)
    (by intro i hi; unfold mask_g13_6_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_47_61.symm)
    (by decide +kernel)

private theorem hst_g13_6_48_55 : statsWU 162 58 25 = (118456, 11245143, 4389164, 1253746039) := groupStats_162_58_25
private def ivs_g13_6_48 : List AQInterval := [⟨55, 188, 1, 6257105, 6950000, 3044078006, 2918752170, 0⟩]
private def mask_g13_6_48 (i : Nat) : Bool := (i == 55)
private def pSt_g13_6_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (118456, 11245143, 4389164, 1253746039)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_48 : checkProfileCanon true 48 13 6 ivs_g13_6_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_48) (mask := mask_g13_6_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_48_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_49_55 : statsWU 161 58 25 = (117572, 11101935, 4355403, 1230546343) := groupStats_161_58_25
private def ivs_g13_6_49 : List AQInterval := [⟨55, 187, 1, 6388176, 6950000, 0, 0, 0⟩]
private def mask_g13_6_49 (i : Nat) : Bool := (i == 55)
private def pSt_g13_6_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (117572, 11101935, 4355403, 1230546343)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_49 : checkProfileCanon true 49 13 6 ivs_g13_6_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_49) (mask := mask_g13_6_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_49_55.symm)
    (by decide +kernel)

private theorem hst_g13_6_50_55 : statsWU 160 58 25 = (116688, 10959611, 4321642, 1207632179) := groupStats_160_58_25
private def ivs_g13_6_50 : List AQInterval := [⟨55, 187, 1, 6519247, 6950000, 0, 0, 0⟩]
private def mask_g13_6_50 (i : Nat) : Bool := (i == 55)
private def pSt_g13_6_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (116688, 10959611, 4321642, 1207632179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_6_50 : checkProfileCanon true 50 13 6 ivs_g13_6_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_6) (ySt := yStLit) (pSt := pSt_g13_6_50) (mask := mask_g13_6_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_6_55.symm)
    (by intro i hi; unfold mask_g13_6_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_6_50_55.symm)
    (by decide +kernel)

theorem groupHi_13_6_ok (d : Nat) (hd1 : 7 ≤ d) (hd2 : d ≤ 50) :
    ∃ ivs : List AQInterval, checkProfileCanon true d 13 6 ivs = true := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => exact ⟨ivs_g13_6_7, hpr_g13_6_7⟩
  | 8 => exact ⟨ivs_g13_6_8, hpr_g13_6_8⟩
  | 9 => exact ⟨ivs_g13_6_9, hpr_g13_6_9⟩
  | 10 => exact ⟨ivs_g13_6_10, hpr_g13_6_10⟩
  | 11 => exact ⟨ivs_g13_6_11, hpr_g13_6_11⟩
  | 12 => exact ⟨ivs_g13_6_12, hpr_g13_6_12⟩
  | 13 => exact ⟨ivs_g13_6_13, hpr_g13_6_13⟩
  | 14 => exact ⟨ivs_g13_6_14, hpr_g13_6_14⟩
  | 15 => exact ⟨ivs_g13_6_15, hpr_g13_6_15⟩
  | 16 => exact ⟨ivs_g13_6_16, hpr_g13_6_16⟩
  | 17 => exact ⟨ivs_g13_6_17, hpr_g13_6_17⟩
  | 18 => exact ⟨ivs_g13_6_18, hpr_g13_6_18⟩
  | 19 => exact ⟨ivs_g13_6_19, hpr_g13_6_19⟩
  | 20 => exact ⟨ivs_g13_6_20, hpr_g13_6_20⟩
  | 21 => exact ⟨ivs_g13_6_21, hpr_g13_6_21⟩
  | 22 => exact ⟨ivs_g13_6_22, hpr_g13_6_22⟩
  | 23 => exact ⟨ivs_g13_6_23, hpr_g13_6_23⟩
  | 24 => exact ⟨ivs_g13_6_24, hpr_g13_6_24⟩
  | 25 => exact ⟨ivs_g13_6_25, hpr_g13_6_25⟩
  | 26 => exact ⟨ivs_g13_6_26, hpr_g13_6_26⟩
  | 27 => exact ⟨ivs_g13_6_27, hpr_g13_6_27⟩
  | 28 => exact ⟨ivs_g13_6_28, hpr_g13_6_28⟩
  | 29 => exact ⟨ivs_g13_6_29, hpr_g13_6_29⟩
  | 30 => exact ⟨ivs_g13_6_30, hpr_g13_6_30⟩
  | 31 => exact ⟨ivs_g13_6_31, hpr_g13_6_31⟩
  | 32 => exact ⟨ivs_g13_6_32, hpr_g13_6_32⟩
  | 33 => exact ⟨ivs_g13_6_33, hpr_g13_6_33⟩
  | 34 => exact ⟨ivs_g13_6_34, hpr_g13_6_34⟩
  | 35 => exact ⟨ivs_g13_6_35, hpr_g13_6_35⟩
  | 36 => exact ⟨ivs_g13_6_36, hpr_g13_6_36⟩
  | 37 => exact ⟨ivs_g13_6_37, hpr_g13_6_37⟩
  | 38 => exact ⟨ivs_g13_6_38, hpr_g13_6_38⟩
  | 39 => exact ⟨ivs_g13_6_39, hpr_g13_6_39⟩
  | 40 => exact ⟨ivs_g13_6_40, hpr_g13_6_40⟩
  | 41 => exact ⟨ivs_g13_6_41, hpr_g13_6_41⟩
  | 42 => exact ⟨ivs_g13_6_42, hpr_g13_6_42⟩
  | 43 => exact ⟨ivs_g13_6_43, hpr_g13_6_43⟩
  | 44 => exact ⟨ivs_g13_6_44, hpr_g13_6_44⟩
  | 45 => exact ⟨ivs_g13_6_45, hpr_g13_6_45⟩
  | 46 => exact ⟨ivs_g13_6_46, hpr_g13_6_46⟩
  | 47 => exact ⟨ivs_g13_6_47, hpr_g13_6_47⟩
  | 48 => exact ⟨ivs_g13_6_48, hpr_g13_6_48⟩
  | 49 => exact ⟨ivs_g13_6_49, hpr_g13_6_49⟩
  | 50 => exact ⟨ivs_g13_6_50, hpr_g13_6_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
