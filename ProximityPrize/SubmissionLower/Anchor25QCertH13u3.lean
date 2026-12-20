import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup31
import ProximityPrize.SubmissionLower.AnchorRankGroup37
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

private abbrev pB_g13_3_5 := baseRank_75_40
private abbrev pT_g13_3_5 := tailRank_75_40
private theorem hpT_g13_3_5 : buildWUTables 75 40 = (pB_g13_3_5, pT_g13_3_5) := rank_eq_75_40
private abbrev pB_g13_3_14 := baseRank_66_33
private abbrev pT_g13_3_14 := tailRank_66_33
private theorem hpT_g13_3_14 : buildWUTables 66 33 = (pB_g13_3_14, pT_g13_3_14) := rank_eq_66_33
private abbrev pB_g13_3_36 := baseRank_87_44
private abbrev pT_g13_3_36 := tailRank_87_44
private theorem hpT_g13_3_36 : buildWUTables 87 44 = (pB_g13_3_36, pT_g13_3_36) := rank_eq_87_44
private abbrev pB_g13_3_42 := baseRank_90_44
private abbrev pT_g13_3_42 := tailRank_90_44
private theorem hpT_g13_3_42 : buildWUTables 90 44 = (pB_g13_3_42, pT_g13_3_42) := rank_eq_90_44
private abbrev pB_g13_3_49 := baseRank_105_51
private abbrev pT_g13_3_49 := tailRank_105_51
private theorem hpT_g13_3_49 : buildWUTables 105 51 = (pB_g13_3_49, pT_g13_3_49) := rank_eq_105_51
private abbrev pB_g13_3_51 := baseRank_80_40
private abbrev pT_g13_3_51 := tailRank_80_40
private theorem hpT_g13_3_51 : buildWUTables 80 40 = (pB_g13_3_51, pT_g13_3_51) := rank_eq_80_40
private abbrev pB_g13_3_55 := baseRank_58_28
private abbrev pT_g13_3_55 := tailRank_58_28
private theorem hpT_g13_3_55 : buildWUTables 58 28 = (pB_g13_3_55, pT_g13_3_55) := rank_eq_58_28
private abbrev pB_g13_3_61 := baseRank_109_52
private abbrev pT_g13_3_61 := tailRank_109_52
private theorem hpT_g13_3_61 : buildWUTables 109 52 = (pB_g13_3_61, pT_g13_3_61) := rank_eq_109_52
private def pTbl_g13_3 (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 5 => (pB_g13_3_5, pT_g13_3_5)
  | 14 => (pB_g13_3_14, pT_g13_3_14)
  | 36 => (pB_g13_3_36, pT_g13_3_36)
  | 42 => (pB_g13_3_42, pT_g13_3_42)
  | 49 => (pB_g13_3_49, pT_g13_3_49)
  | 51 => (pB_g13_3_51, pT_g13_3_51)
  | 55 => (pB_g13_3_55, pT_g13_3_55)
  | 61 => (pB_g13_3_61, pT_g13_3_61)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

private theorem hst_g13_3_10_14 : statsWU 264 66 33 = (268192, 39715247, 11534534, 7109912975) := groupStats_264_66_33
private def ivs_g13_3_10 : List AQInterval := [⟨14, 221, 2, 1276407, 4394591, 61050274593, 60234784455, 0⟩, ⟨14, 202, 1, 4394592, 6950000, 0, 0, 0⟩]
private def mask_g13_3_10 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_10 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (268192, 39715247, 11534534, 7109912975)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_10 : checkProfileCanon true 10 13 3 ivs_g13_3_10 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_10) (mask := mask_g13_3_10) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_10 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_10_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_11_14 : statsWU 263 66 33 = (267036, 39410063, 11483857, 7029344399) := groupStats_263_66_33
private def ivs_g13_3_11 : List AQInterval := [⟨14, 223, 2, 1407478, 4613825, 50453545979, 49746100855, 0⟩, ⟨14, 203, 1, 4613826, 6950000, 0, 0, 0⟩]
private def mask_g13_3_11 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_11 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (267036, 39410063, 11483857, 7029344399)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_11 : checkProfileCanon true 11 13 3 ivs_g13_3_11 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_11) (mask := mask_g13_3_11) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_11 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_11_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_12_14 : statsWU 262 66 33 = (265880, 39106035, 11433180, 6949385035) := groupStats_262_66_33
private def ivs_g13_3_12 : List AQInterval := [⟨14, 225, 2, 1538549, 4798228, 41560762597, 40938054232, 0⟩, ⟨14, 204, 1, 4798229, 6950000, 0, 0, 0⟩]
private def mask_g13_3_12 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_12 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (265880, 39106035, 11433180, 6949385035)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_12 : checkProfileCanon true 12 13 3 ivs_g13_3_12 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_12) (mask := mask_g13_3_12) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_12 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_12_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_13_14 : statsWU 261 66 33 = (264724, 38803163, 11382503, 6870032571) := groupStats_261_66_33
private def ivs_g13_3_13 : List AQInterval := [⟨14, 227, 2, 1669620, 4958300, 33859792272, 33305517863, 0⟩, ⟨14, 205, 1, 4958301, 6950000, 0, 0, 0⟩]
private def mask_g13_3_13 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_13 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (264724, 38803163, 11382503, 6870032571)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_13 : checkProfileCanon true 13 13 3 ivs_g13_3_13 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_13) (mask := mask_g13_3_13) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_13 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_13_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_14_14 : statsWU 260 66 33 = (263568, 38501447, 11331826, 6791284695) := groupStats_260_66_33
private def ivs_g13_3_14 : List AQInterval := [⟨14, 229, 2, 1800691, 5099919, 27024675744, 26526986206, 0⟩, ⟨14, 206, 1, 5099920, 6950000, 0, 0, 0⟩]
private def mask_g13_3_14 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_14 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (263568, 38501447, 11331826, 6791284695)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_14 : checkProfileCanon true 14 13 3 ivs_g13_3_14 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_14) (mask := mask_g13_3_14) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_14 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_14_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_15_14 : statsWU 259 66 33 = (262412, 38200887, 11281149, 6713139095) := groupStats_259_66_33
private def ivs_g13_3_15 : List AQInterval := [⟨14, 230, 2, 1931762, 5231437, 17261987874, 16812237002, 0⟩, ⟨14, 207, 1, 5231438, 6950000, 0, 0, 0⟩]
private def mask_g13_3_15 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_15 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (262412, 38200887, 11281149, 6713139095)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_15 : checkProfileCanon true 15 13 3 ivs_g13_3_15 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_15) (mask := mask_g13_3_15) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_15 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_15_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_16_14 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) := groupStats_258_66_33
private def ivs_g13_3_16 : List AQInterval := [⟨14, 232, 2, 2062833, 5349966, 11549768790, 11140721787, 0⟩, ⟨14, 207, 1, 5349967, 6950000, 0, 0, 0⟩]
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
private def ivs_g13_3_17 : List AQInterval := [⟨14, 234, 2, 2193904, 5458050, 6225264304, 5851581228, 0⟩, ⟨14, 208, 1, 5458051, 6950000, 0, 0, 0⟩]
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
private def ivs_g13_3_18 : List AQInterval := [⟨14, 236, 2, 2324975, 5548515, 1530039657, 1120150807, 0⟩, ⟨14, 208, 1, 5548516, 6950000, 0, 0, 0⟩]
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

private theorem hst_g13_3_19_14 : statsWU 255 66 33 = (257788, 37010207, 11078441, 6406533215) := groupStats_255_66_33
private def ivs_g13_3_19 : List AQInterval := [⟨14, 238, 2, 2456046, 5555315, 0, 0, 0⟩, ⟨14, 209, 1, 5555316, 6950000, 0, 0, 0⟩]
private def mask_g13_3_19 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_19 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (257788, 37010207, 11078441, 6406533215)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_19 : checkProfileCanon true 19 13 3 ivs_g13_3_19 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_19) (mask := mask_g13_3_19) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_19 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_19_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_20_14 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) := groupStats_254_66_33
private def ivs_g13_3_20 : List AQInterval := [⟨14, 241, 2, 2587117, 5505329, 854330947, 493588077, 0⟩, ⟨14, 208, 1, 5505330, 6950000, 0, 0, 0⟩]
private def mask_g13_3_20 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_20 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (256632, 36715427, 11027764, 6331364315)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_20 : checkProfileCanon true 20 13 3 ivs_g13_3_20 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_20) (mask := mask_g13_3_20) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_20 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_20_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_21_14 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) := groupStats_253_66_33
private def ivs_g13_3_21 : List AQInterval := [⟨14, 240, 2, 2718188, 5258120, 0, 0, 0⟩, ⟨14, 207, 1, 5258121, 6950000, 0, 0, 0⟩]
private def mask_g13_3_21 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_21 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (255476, 36421803, 10977087, 6256783819)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_21 : checkProfileCanon true 21 13 3 ivs_g13_3_21 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_21) (mask := mask_g13_3_21) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_21 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_21_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_22_14 : statsWU 252 66 33 = (254320, 36129335, 10926410, 6182789415) := groupStats_252_66_33
private def ivs_g13_3_22 : List AQInterval := [⟨14, 235, 2, 2849259, 4519953, 0, 0, 0⟩, ⟨14, 203, 1, 4519954, 6950000, 78470931564, 78313071264, 0⟩]
private def mask_g13_3_22 (i : Nat) : Bool := (i == 14)
private def pSt_g13_3_22 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 14 => (254320, 36129335, 10926410, 6182789415)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_22 : checkProfileCanon true 22 13 3 ivs_g13_3_22 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_22) (mask := mask_g13_3_22) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_14.symm)
    (by intro i hi; unfold mask_g13_3_22 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_22_14.symm)
    (by decide +kernel)

private theorem hst_g13_3_23_5 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) := groupStats_261_75_40
private def ivs_g13_3_23 : List AQInterval := [⟨5, 248, 2, 2980330, 5140511, 29207584821, 28589745307, 0⟩, ⟨5, 214, 1, 5140512, 6950000, 111030266363, 110850015551, 0⟩]
private def mask_g13_3_23 (i : Nat) : Bool := (i == 5)
private def pSt_g13_3_23 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (332709, 49473853, 16214068, 8795097701)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_23 : checkProfileCanon true 23 13 3 ivs_g13_3_23 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_23) (mask := mask_g13_3_23) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_5.symm)
    (by intro i hi; unfold mask_g13_3_23 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_23_5.symm)
    (by decide +kernel)

private theorem hst_g13_3_24_5 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) := groupStats_260_75_40
private def ivs_g13_3_24 : List AQInterval := [⟨5, 250, 2, 3111401, 5291365, 19850892496, 19306147828, 0⟩, ⟨5, 215, 1, 5291366, 6950000, 98554080883, 98374074420, 0⟩]
private def mask_g13_3_24 (i : Nat) : Bool := (i == 5)
private def pSt_g13_3_24 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (331227, 49087051, 16140215, 8694142379)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_24 : checkProfileCanon true 24 13 3 ivs_g13_3_24 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_24) (mask := mask_g13_3_24) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_5.symm)
    (by intro i hi; unfold mask_g13_3_24 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_24_5.symm)
    (by decide +kernel)

private theorem hst_g13_3_25_5 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) := groupStats_259_75_40
private def ivs_g13_3_25 : List AQInterval := [⟨5, 252, 2, 3242472, 5425022, 11417706640, 10911408025, 0⟩, ⟨5, 216, 1, 5425023, 6950000, 89394965919, 89217593761, 0⟩]
private def mask_g13_3_25 (i : Nat) : Bool := (i == 5)
private def pSt_g13_3_25 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (329745, 48701731, 16066362, 8593959179)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_25 : checkProfileCanon true 25 13 3 ivs_g13_3_25 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_25) (mask := mask_g13_3_25) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_5.symm)
    (by intro i hi; unfold mask_g13_3_25 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_25_5.symm)
    (by decide +kernel)

private theorem hst_g13_3_26_5 : statsWU 258 75 40 = (328263, 48317893, 15992509, 8494545137) := groupStats_258_75_40
private def ivs_g13_3_26 : List AQInterval := [⟨5, 253, 2, 3373543, 5535399, 0, 0, 0⟩, ⟨5, 216, 1, 5535400, 6950000, 89732851075, 89553366787, 0⟩]
private def mask_g13_3_26 (i : Nat) : Bool := (i == 5)
private def pSt_g13_3_26 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 5 => (328263, 48317893, 15992509, 8494545137)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_26 : checkProfileCanon true 26 13 3 ivs_g13_3_26 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_26) (mask := mask_g13_3_26) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_5.symm)
    (by intro i hi; unfold mask_g13_3_26 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_26_5.symm)
    (by decide +kernel)

private theorem hst_g13_3_27_51 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) := groupStats_273_80_40
private def ivs_g13_3_27 : List AQInterval := [⟨51, 262, 2, 3504614, 5275924, 65214386630, 62586606064, 0⟩, ⟨51, 281, 2, 5275925, 6950000, 0, 0, 0⟩]
private def mask_g13_3_27 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_27 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (393354, 61324561, 20444240, 11410374169)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_27 : checkProfileCanon true 27 13 3 ivs_g13_3_27 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_27) (mask := mask_g13_3_27) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_27 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_27_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_28_51 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) := groupStats_272_80_40
private def ivs_g13_3_28 : List AQInterval := [⟨51, 265, 2, 3635685, 5551454, 50819369395, 49923927347, 0⟩, ⟨51, 282, 2, 5551455, 6950000, 0, 0, 0⟩]
private def mask_g13_3_28 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_28 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (391673, 60865648, 20354860, 11285090920)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_28 : checkProfileCanon true 28 13 3 ivs_g13_3_28 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_28) (mask := mask_g13_3_28) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_28 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_28_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_29_51 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) := groupStats_271_80_40
private def ivs_g13_3_29 : List AQInterval := [⟨51, 267, 2, 3766756, 5750969, 36788565569, 36029156983, 0⟩, ⟨51, 284, 2, 5750970, 6950000, 0, 0, 0⟩]
private def mask_g13_3_29 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_29 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (389992, 60408416, 20265480, 11160723816)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_29 : checkProfileCanon true 29 13 3 ivs_g13_3_29 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_29) (mask := mask_g13_3_29) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_29 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_29_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_30_51 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) := groupStats_270_80_40
private def ivs_g13_3_30 : List AQInterval := [⟨51, 269, 2, 3897827, 5921647, 24823522662, 24168591948, 0⟩, ⟨51, 232, 1, 5921648, 6950000, 178806319710, 178140599372, 0⟩]
private def mask_g13_3_30 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_30 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (388311, 59952865, 20176100, 11037269495)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_30 : checkProfileCanon true 30 13 3 ivs_g13_3_30 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_30) (mask := mask_g13_3_30) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_30 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_30_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_31_51 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) := groupStats_269_80_40
private def ivs_g13_3_31 : List AQInterval := [⟨51, 271, 2, 4028898, 6066717, 14711500383, 14068473714, 0⟩, ⟨51, 232, 1, 6066718, 6950000, 173452416929, 172883889769, 0⟩]
private def mask_g13_3_31 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_31 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (386630, 59498995, 20086720, 10914724595)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_31 : checkProfileCanon true 31 13 3 ivs_g13_3_31 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_31) (mask := mask_g13_3_31) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_31 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_31_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_32_51 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) := groupStats_268_80_40
private def ivs_g13_3_32 : List AQInterval := [⟨51, 273, 2, 4159969, 6192931, 5800977281, 5128649232, 0⟩, ⟨51, 233, 1, 6192932, 6950000, 149368840594, 148989112330, 0⟩]
private def mask_g13_3_32 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_32 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (384949, 59046806, 19997340, 10793085754)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_32 : checkProfileCanon true 32 13 3 ivs_g13_3_32 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_32) (mask := mask_g13_3_32) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_32 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_32_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_33_51 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) := groupStats_267_80_40
private def ivs_g13_3_33 : List AQInterval := [⟨51, 275, 2, 4291040, 6262344, 0, 0, 0⟩, ⟨51, 234, 1, 6262345, 6950000, 149185634446, 148820025174, 0⟩]
private def mask_g13_3_33 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_33 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (383268, 58596298, 19907960, 10672349610)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_33 : checkProfileCanon true 33 13 3 ivs_g13_3_33 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_33) (mask := mask_g13_3_33) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_33 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_33_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_34_51 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) := groupStats_266_80_40
private def ivs_g13_3_34 : List AQInterval := [⟨51, 278, 2, 4422111, 6239371, 854584220, 298069841, 0⟩, ⟨51, 237, 1, 6239372, 6950000, 166994715220, 166461157059, 0⟩]
private def mask_g13_3_34 (i : Nat) : Bool := (i == 51)
private def pSt_g13_3_34 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 51 => (381587, 58147471, 19818580, 10552512801)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_34 : checkProfileCanon true 34 13 3 ivs_g13_3_34 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_34) (mask := mask_g13_3_34) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_51.symm)
    (by intro i hi; unfold mask_g13_3_34 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_34_51.symm)
    (by decide +kernel)

private theorem hst_g13_3_35_36 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) := groupStats_270_87_44
private def ivs_g13_3_35 : List AQInterval := [⟨36, 279, 2, 4553182, 6565077, 17626374462, 16897168283, 0⟩, ⟨36, 283, 2, 6565078, 6950000, 0, 0, 0⟩]
private def mask_g13_3_35 (i : Nat) : Bool := (i == 36)
private def pSt_g13_3_35 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (450450, 70281420, 25397790, 12982483470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_35 : checkProfileCanon true 35 13 3 ivs_g13_3_35 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_35) (mask := mask_g13_3_35) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_36.symm)
    (by intro i hi; unfold mask_g13_3_35 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_35_36.symm)
    (by decide +kernel)

private theorem hst_g13_3_36_36 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_44
private def ivs_g13_3_36 : List AQInterval := [⟨36, 281, 2, 4684253, 6729531, 4154231002, 3378742724, 0⟩, ⟨36, 285, 2, 6729532, 6950000, 0, 0, 0⟩]
private def mask_g13_3_36 (i : Nat) : Bool := (i == 36)
private def pSt_g13_3_36 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (448470, 69746820, 25283280, 12838141470)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_36 : checkProfileCanon true 36 13 3 ivs_g13_3_36 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_36) (mask := mask_g13_3_36) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_36.symm)
    (by intro i hi; unfold mask_g13_3_36 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_36_36.symm)
    (by decide +kernel)

private theorem hst_g13_3_37_36 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) := groupStats_268_87_44
private def ivs_g13_3_37 : List AQInterval := [⟨36, 284, 2, 4815324, 6851794, 0, 0, 0⟩, ⟨36, 286, 2, 6851795, 6950000, 0, 0, 0⟩]
private def mask_g13_3_37 (i : Nat) : Bool := (i == 36)
private def pSt_g13_3_37 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (446490, 69214200, 25168770, 12694866690)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_37 : checkProfileCanon true 37 13 3 ivs_g13_3_37 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_37) (mask := mask_g13_3_37) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_36.symm)
    (by intro i hi; unfold mask_g13_3_37 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_37_36.symm)
    (by decide +kernel)

private theorem hst_g13_3_38_36 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) := groupStats_267_87_44
private def ivs_g13_3_38 : List AQInterval := [⟨36, 287, 2, 4946395, 6900387, 0, 0, 0⟩, ⟨36, 289, 2, 6900388, 6950000, 0, 0, 0⟩]
private def mask_g13_3_38 (i : Nat) : Bool := (i == 36)
private def pSt_g13_3_38 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (444510, 68683560, 25054260, 12552655170)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_38 : checkProfileCanon true 38 13 3 ivs_g13_3_38 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_38) (mask := mask_g13_3_38) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_36.symm)
    (by intro i hi; unfold mask_g13_3_38 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_38_36.symm)
    (by decide +kernel)

private theorem hst_g13_3_39_36 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) := groupStats_266_87_44
private def ivs_g13_3_39 : List AQInterval := [⟨36, 289, 2, 5077466, 6802292, 0, 0, 0⟩, ⟨36, 242, 1, 6802293, 6950000, 179673037368, 179004466257, 0⟩]
private def mask_g13_3_39 (i : Nat) : Bool := (i == 36)
private def pSt_g13_3_39 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (442530, 68154900, 24939750, 12411502950)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_39 : checkProfileCanon true 39 13 3 ivs_g13_3_39 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_39) (mask := mask_g13_3_39) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_36.symm)
    (by intro i hi; unfold mask_g13_3_39 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_39_36.symm)
    (by decide +kernel)

private theorem hst_g13_3_40_36 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) := groupStats_265_87_44
private theorem hst_g13_3_40_55 : statsWU 170 58 28 = (127658, 12634546, 4777924, 1474500244) := groupStats_170_58_28
private def ivs_g13_3_40 : List AQInterval := [⟨36, 284, 2, 5208537, 6278633, 0, 0, 0⟩, ⟨55, 177, 1, 6278634, 6950000, 0, 0, 0⟩]
private def mask_g13_3_40 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_3_40 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (440550, 67628220, 24825240, 12271406070)
  | 55 => (127658, 12634546, 4777924, 1474500244)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_40 : checkProfileCanon true 40 13 3 ivs_g13_3_40 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_40) (mask := mask_g13_3_40) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_36.symm | inr hi => subst hi; exact hpT_g13_3_55.symm)
    (by intro i hi; unfold mask_g13_3_40 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_40_36.symm | inr hi => subst hi; exact hst_g13_3_40_55.symm)
    (by decide +kernel)

private theorem hst_g13_3_41_36 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) := groupStats_264_87_44
private theorem hst_g13_3_41_55 : statsWU 169 58 28 = (126759, 12481716, 4743327, 1448519144) := groupStats_169_58_28
private def ivs_g13_3_41 : List AQInterval := [⟨36, 286, 2, 5339608, 5829783, 0, 0, 0⟩, ⟨55, 179, 1, 5829784, 6950000, 10901102934, 10776656137, 0⟩]
private def mask_g13_3_41 (i : Nat) : Bool := (i == 36) || ((i == 55))
private def pSt_g13_3_41 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 36 => (438570, 67103520, 24710730, 12132360570)
  | 55 => (126759, 12481716, 4743327, 1448519144)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_41 : checkProfileCanon true 41 13 3 ivs_g13_3_41 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_41) (mask := mask_g13_3_41) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hpT_g13_3_36.symm | inr hi => subst hi; exact hpT_g13_3_55.symm)
    (by intro i hi; unfold mask_g13_3_41 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; cases hi with | inl h => subst h; exact hst_g13_3_41_36.symm | inr hi => subst hi; exact hst_g13_3_41_55.symm)
    (by decide +kernel)

private theorem hst_g13_3_42_42 : statsWU 313 90 44 = (568935, 101466420, 33289335, 21626732280) := groupStats_313_90_44
private def ivs_g13_3_42 : List AQInterval := [⟨42, 318, 2, 5470679, 6950000, 60914005536, 58324495447, 0⟩]
private def mask_g13_3_42 (i : Nat) : Bool := (i == 42)
private def pSt_g13_3_42 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 42 => (568935, 101466420, 33289335, 21626732280)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_42 : checkProfileCanon true 42 13 3 ivs_g13_3_42 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_42) (mask := mask_g13_3_42) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_42.symm)
    (by intro i hi; unfold mask_g13_3_42 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_42_42.symm)
    (by decide +kernel)

private theorem hst_g13_3_43_49 : statsWU 277 105 51 = (644930, 105569750, 43657042, 20166926780) := groupStats_277_105_51
private def ivs_g13_3_43 : List AQInterval := [⟨49, 294, 2, 5601750, 6950000, 66580630035, 64973838094, 0⟩]
private def mask_g13_3_43 (i : Nat) : Bool := (i == 49)
private def pSt_g13_3_43 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (644930, 105569750, 43657042, 20166926780)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_43 : checkProfileCanon true 43 13 3 ivs_g13_3_43 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_43) (mask := mask_g13_3_43) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_49.symm)
    (by intro i hi; unfold mask_g13_3_43 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_43_49.symm)
    (by decide +kernel)

private theorem hst_g13_3_44_49 : statsWU 276 105 51 = (642070, 104777530, 43457388, 19947481840) := groupStats_276_105_51
private def ivs_g13_3_44 : List AQInterval := [⟨49, 293, 2, 5732821, 6950000, 40281281156, 39223724673, 0⟩]
private def mask_g13_3_44 (i : Nat) : Bool := (i == 49)
private def pSt_g13_3_44 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 49 => (642070, 104777530, 43457388, 19947481840)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_44 : checkProfileCanon true 44 13 3 ivs_g13_3_44 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_44) (mask := mask_g13_3_44) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_49.symm)
    (by intro i hi; unfold mask_g13_3_44 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_44_49.symm)
    (by decide +kernel)

private theorem hst_g13_3_45_61 : statsWU 291 109 52 = (730075, 125330054, 51299283, 25133617282) := groupStats_291_109_52
private def ivs_g13_3_45 : List AQInterval := [⟨61, 307, 2, 5863892, 6950000, 88860430189, 87168535150, 0⟩]
private def mask_g13_3_45 (i : Nat) : Bool := (i == 61)
private def pSt_g13_3_45 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (730075, 125330054, 51299283, 25133617282)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_45 : checkProfileCanon true 45 13 3 ivs_g13_3_45 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_45) (mask := mask_g13_3_45) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_61.symm)
    (by intro i hi; unfold mask_g13_3_45 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_45_61.symm)
    (by decide +kernel)

private theorem hst_g13_3_46_61 : statsWU 290 109 52 = (727001, 124435520, 51076630, 24873307888) := groupStats_290_109_52
private def ivs_g13_3_46 : List AQInterval := [⟨61, 306, 2, 5994963, 6950000, 54492437591, 53190687214, 0⟩]
private def mask_g13_3_46 (i : Nat) : Bool := (i == 61)
private def pSt_g13_3_46 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (727001, 124435520, 51076630, 24873307888)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_46 : checkProfileCanon true 46 13 3 ivs_g13_3_46 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_46) (mask := mask_g13_3_46) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_61.symm)
    (by intro i hi; unfold mask_g13_3_46 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_46_61.symm)
    (by decide +kernel)

private theorem hst_g13_3_47_61 : statsWU 289 109 52 = (723927, 123544060, 50853977, 24614784488) := groupStats_289_109_52
private def ivs_g13_3_47 : List AQInterval := [⟨61, 305, 2, 6126034, 6950000, 46273962895, 45159981200, 0⟩]
private def mask_g13_3_47 (i : Nat) : Bool := (i == 61)
private def pSt_g13_3_47 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (723927, 123544060, 50853977, 24614784488)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_47 : checkProfileCanon true 47 13 3 ivs_g13_3_47 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_47) (mask := mask_g13_3_47) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_61.symm)
    (by intro i hi; unfold mask_g13_3_47 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_47_61.symm)
    (by decide +kernel)

private theorem hst_g13_3_48_61 : statsWU 288 109 52 = (720853, 122655674, 50631324, 24358040934) := groupStats_288_109_52
private def ivs_g13_3_48 : List AQInterval := [⟨61, 305, 2, 6257105, 6950000, 24415457256, 23690981442, 0⟩]
private def mask_g13_3_48 (i : Nat) : Bool := (i == 61)
private def pSt_g13_3_48 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 61 => (720853, 122655674, 50631324, 24358040934)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_48 : checkProfileCanon true 48 13 3 ivs_g13_3_48 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_48) (mask := mask_g13_3_48) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_61.symm)
    (by intro i hi; unfold mask_g13_3_48 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_48_61.symm)
    (by decide +kernel)

private theorem hst_g13_3_49_55 : statsWU 161 58 28 = (119567, 11291440, 4466551, 1251490708) := groupStats_161_58_28
private def ivs_g13_3_49 : List AQInterval := [⟨55, 188, 1, 6388176, 6950000, 10477903154, 10172184386, 0⟩]
private def mask_g13_3_49 (i : Nat) : Bool := (i == 55)
private def pSt_g13_3_49 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (119567, 11291440, 4466551, 1251490708)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_49 : checkProfileCanon true 49 13 3 ivs_g13_3_49 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_49) (mask := mask_g13_3_49) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_55.symm)
    (by intro i hi; unfold mask_g13_3_49 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_49_55.symm)
    (by decide +kernel)

private theorem hst_g13_3_50_55 : statsWU 160 58 28 = (118668, 11146701, 4431954, 1228187729) := groupStats_160_58_28
private def ivs_g13_3_50 : List AQInterval := [⟨55, 188, 1, 6519247, 6950000, 457606968, 355354852, 0⟩]
private def mask_g13_3_50 (i : Nat) : Bool := (i == 55)
private def pSt_g13_3_50 (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 55 => (118668, 11146701, 4431954, 1228187729)
  | _ => (0, 0, 0, 0)
private theorem hpr_g13_3_50 : checkProfileCanon true 50 13 3 ivs_g13_3_50 = true :=
  checkProfileCanon_of_cache (yTbl := yTblLit) (pTbl := pTbl_g13_3) (ySt := yStLit) (pSt := pSt_g13_3_50) (mask := mask_g13_3_50) hyTblLit_eq hyStLit_eq (by decide +kernel)
    (by intro i hi; unfold mask_g13_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hpT_g13_3_55.symm)
    (by intro i hi; unfold mask_g13_3_50 at hi; simp only [Bool.or_eq_true, beq_iff_eq] at hi; subst hi; exact hst_g13_3_50_55.symm)
    (by decide +kernel)

theorem groupHi_13_3_ok (d : Nat) (hd1 : 10 ≤ d) (hd2 : d ≤ 50) :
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
  | 47 => exact ⟨ivs_g13_3_47, hpr_g13_3_47⟩
  | 48 => exact ⟨ivs_g13_3_48, hpr_g13_3_48⟩
  | 49 => exact ⟨ivs_g13_3_49, hpr_g13_3_49⟩
  | 50 => exact ⟨ivs_g13_3_50, hpr_g13_3_50⟩
  | _ + 51 => omega

end Koala7000.Anchor25QCert
